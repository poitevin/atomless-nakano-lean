# Explicit axioms for atomless Nakano lattices

Lean companion to Pedro Poitevin's paper *Explicit axioms for atomless Nakano lattices*.
For a compact interval `K = [r,s] ⊆ [1,∞)`, including `r = s`, the paper characterizes
atomless Nakano lattices whose exponent has essential range `K`.

## Build and check

Install the toolchain in [`lean-toolchain`](lean-toolchain) (Lean 4.29.1). From the
root of this checkout, run

```sh
lake --no-cache build
lake env lean tools/Check.lean
```

Once the toolchain is installed, the build can run offline. The checkout includes
Mathlib 4.29.1 and all other Lake dependencies under `vendor/`. A first build
compiles the dependencies from source. [`packet.json`](packet.json) records the
upstream revisions, and `shasum -a 256 -c sources.sha256` checks the source inventory.

```sh
printf '%s\n' 'import AtomlessNakano' \
  '#check AtomlessNakano.theory_countable' \
  '#check AtomlessNakano.models_iff_hasAtomlessNakanoPresentation' \
  '#print axioms AtomlessNakano.models_iff_hasAtomlessNakanoPresentation' |
  lake env lean --stdin
```

[The check](tools/Check.lean) expands the definition of the theory into its
seven axiom families with the specified tolerances. It checks the statements
of countability and the characterization, then traces both proofs. It fails
if the umbrella `Mathlib` module is loaded or if a proof uses an axiom
outside `propext`, `Classical.choice` and `Quot.sound`.

Version [v0.1.1](https://github.com/poitevin/atomless-nakano-lean/releases/tag/v0.1.1)
uses targeted Mathlib imports. The definitions, theorem statements and proof
bodies are unchanged from [v0.1.0](https://github.com/poitevin/atomless-nakano-lean/releases/tag/v0.1.0).
Both versions include the third-party source files for offline builds.

## Correspondence with the paper

| Paper | Lean |
| --- | --- |
| Countable theory `Σ_Nak,K` and its countability | [`AtomlessNakano.theory` and `AtomlessNakano.theory_countable`](AtomlessNakano/Theory.lean) |
| Closed-ball structure of an atomless Nakano lattice with essential exponent range `K` | [`AtomlessNakano.HasAtomlessNakanoPresentation`](AtomlessNakano/Characterization.lean) |
| Theorem 11.1 | [`AtomlessNakano.models_iff_hasAtomlessNakanoPresentation`](AtomlessNakano/Characterization.lean) |

The presentation uses a strictly localizable atomless measure space and an
isomorphism preserving the norm and modular predicates. The characterization
assumes complete ball sorts and `2^s ≤ k₀`.

The numbering follows the version with the direct proof in Sections 7–11.
Lean first checks [necessity](AtomlessNakano/LocalizedNecessity.lean#L166).
For the converse it represents principal bands, identifies the exponent
[as a Radon–Nikodym derivative](AtomlessNakano/IndicatorDerivativeMeasure.lean#L161),
and proves the [indicator formula](AtomlessNakano/ModelIndicatorIntegral.lean#L38).
The [local representations](AtomlessNakano/ModelBandNakano.lean#L37) give
a [global representation](AtomlessNakano/ModelGlobalNakano.lean#L34).
The final steps prove [atomlessness](AtomlessNakano/ModelAtomless.lean#L96)
and [the essential range assertion](AtomlessNakano/ModelExponentRange.lean#L70).
The formalization uses the convexity clause (OL3) in
[`modelScalingModular`](AtomlessNakano/ModelIndicatorMeasures.lean#L58).

## License

The companion and the bundled research code in `vendor/continuous_logic`
and `vendor/gurarij_banach_lattice` use the [Apache License 2.0](LICENSE).
Other vendored dependencies retain the license notices in their own directories.
