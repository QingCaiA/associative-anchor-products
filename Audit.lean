import AnchorProducts
import Lean.Util.CollectAxioms

/-! Check all logical declarations from this library, including private lemmas. No part of the proofs imports this file. -/

open Lean

#check @AnchorProducts.problem80
#check @AnchorProducts.problem90
#check @AnchorProducts.matrix_classification
#check @AnchorProducts.input_classification
#check @AnchorProducts.chart_classification

#print axioms AnchorProducts.problem80
#print axioms AnchorProducts.problem90
#print axioms AnchorProducts.star_difference
#print axioms AnchorProducts.input_classification
#print axioms AnchorProducts.bilinear_classification
#print axioms AnchorProducts.matrix_classification
#print axioms AnchorProducts.chart_classification

run_cmd do
  let env ← getEnv
  let mut decls : Array Name := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`AnchorProducts).isPrefixOf mod then
      modules := modules + 1
      -- The compiler also stores unsafe runtime specializations. Those are
      -- not kernel proofs. Traverse every logical root and all its dependencies.
      for c in data.constants do
        unless c.isUnsafe do
          decls := decls.push c.name
  if decls.isEmpty then
    throwError "No AnchorProducts declarations found"
  -- Share the traversal state across roots, as many proofs share dependencies.
  let checkAll : CollectAxioms.M Unit := decls.forM CollectAxioms.collect
  let (_, result) := (checkAll.run env).run {}
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in result.axioms do
    unless permitted.contains ax do
      throwError "Unexpected axiom in project: {ax}"
  logInfo m!"Checked {decls.size} declarations in {modules} modules. Axioms: {result.axioms}"
