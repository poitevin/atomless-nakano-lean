# Explicit axioms for atomless Nakano lattices

Lean companion to Pedro Poitevin's paper *Explicit axioms for atomless Nakano lattices*.
For a compact interval `K = [r,s] ⊆ [1,∞)`, including `r = s`, the paper characterizes
atomless Nakano lattices whose exponent has essential range `K`.

## Build and check

Install the toolchain in [`lean-toolchain`](lean-toolchain) (Lean 4.29.1). From the
root of this checkout, run:

```sh
lake --no-cache build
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

The characterization uses `propext`, `Classical.choice`, and `Quot.sound`.

## Correspondence with the paper

| Paper | Lean |
| --- | --- |
| Countable theory `Σ_Nak,K` and its countability | [`AtomlessNakano.theory` and `AtomlessNakano.theory_countable`](AtomlessNakano/Theory.lean) |
| Closed-ball structure of an atomless Nakano lattice with essential exponent range `K` | [`AtomlessNakano.HasAtomlessNakanoPresentation`](AtomlessNakano/Characterization.lean) |
| Theorem 11.1 | [`AtomlessNakano.models_iff_hasAtomlessNakanoPresentation`](AtomlessNakano/Characterization.lean) |

The presentation uses a strictly localizable atomless measure space and an
isomorphism preserving the norm and modular predicates. The characterization
assumes complete ball sorts and `2^s ≤ k₀`.

## License

The companion and the bundled research code in `vendor/continuous_logic`
and `vendor/gurarij_banach_lattice` use the [Apache License 2.0](LICENSE).
Other vendored dependencies retain the license notices in their own directories.
