import Lake
open Lake DSL System

package proofwidgets

/-- Install the pinned release's JavaScript bundles for Lean's `include_str`. -/
target widgetJsAll pkg : Unit := do
  let sources ← inputDir (pkg.dir / "offline-js") false (·.extension == some "js")
  sources.mapM fun files => do
    let directory := pkg.buildDir / "js"
    IO.FS.createDirAll directory
    for file in files do
      let some name := file.fileName | error s!"Invalid widget asset path: {file}"
      let destination := directory / name
      let bytes ← IO.FS.readBinFile file
      let installed ← if ← destination.pathExists then
        pure ((← IO.FS.readBinFile destination) == bytes)
      else
        pure false
      unless installed do IO.FS.writeBinFile destination bytes

@[default_target]
lean_lib ProofWidgets where
  needs := #[widgetJsAll]

lean_lib ProofWidgets.Demos where
  needs := #[widgetJsAll]
  globs := #[.submodules `ProofWidgets.Demos]
