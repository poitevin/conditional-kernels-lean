import ConditionalKernelsPaper.RelativeProduct
import ConditionalKernelsPaper.Nondividing
import ConditionalKernelsPaper.ParameterBands
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Traverse the declarations used by types and proofs, including private lemmas.
Module counts include only modules contributing such declarations. -/

namespace ConditionalKernelsPaper
open Lean Elab Command NakanoLattices NakanoLattices.BooleanNakanoSpace

def auditProof (root : Name) (required : List Name := []) (baseline := false)
    (standaloneFree := false) :
    CommandElabM Unit := do
  let env ← getEnv
  let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
  for ax in deps.axioms do
    unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "{root} uses unexpected axiom {ax}"
  for n in required do
    unless deps.visited.contains n do
      throwError "{root} no longer uses {n}"
  let mut used : NameSet := {}
  for n in deps.visited.toList do
    unless baseline do
      let s := n.toString
      if ["BooleanStone", "booleanStone", "Loomis", "Sikorski", "BooleanNakanoData",
          "intrinsicScalarRepresentation", "MeasureTheory.condExp", "standardNakanoStructure",
          "Axioms2.finite_standard_models", "exists_finiteRelativeProduct", "concreteAnchoredKernel"].any
          (fun part => s.contains part) then
        throwError "{root} reaches {n}"
    if let some i := env.getModuleIdxFor? n then
      let owner := env.header.moduleNames[i.toNat]!
      if standaloneFree && (`ConditionalKernelsNondividing).isPrefixOf owner then
        throwError "{root} uses {n} from {owner}"
      used := used.insert owner
  let count (p : String) := (used.toList.filter fun n => n.toString.startsWith p).length
  logInfo m!"{root}, axioms {deps.axioms}, manuscript modules {count "NakanoLattices."}, foundations modules {count "NakanoFoundations."}, kernels modules {count "ConditionalKernelsNondividing."}"

run_cmd do
  auditProof ``relativeProduct
    [``RelativeGridCompletion.mixed_moment, ``RelativeGridCompletion.copies_eq_iff,
     ``RelativeGridCompletion.leftScalar_right_eventIntegral, ``exists_booleanBoundedDensity]
    (standaloneFree := true)
  auditProof ``relativeVariance
    [``RelativeGridCompletion.integral_squaredDifference, ``exists_booleanBoundedDensity]
    (standaloneFree := true)
  auditProof ``independentCopy
    [``RelativeGridCompletion.conditionalLaw_right_image,
     ``booleanConditionalLawAgreement_iff_independence, ``exists_booleanBoundedDensity]
    (standaloneFree := true)
  auditProof ``principalBandForTuple
    [``generated_disjointComplements, ``exists_parameterCoveringAnchor,
     ``exists_countable_isLUB, ``booleanScalarSupport_positiveSupportSum]
    (standaloneFree := true)
  auditProof ``ratioLimits
    [``conditionalScaleSupportMeasure_finite, ``supportRatio_error_mass_tendsto_zero,
     ``supportRatio_modular_eq_projection, ``booleanAEConverges_iff_strictCuts,
     ``BooleanSigmaMeasureData.mass_disjointSup]
    (standaloneFree := true)
  auditProof ``parameterRatioAlgebra_restrictions
    [``supportRatioAlgebra_sSup_mem, ``finiteSigmaSubalgebra_exists_isLUB,
     ``supportRatio_cut_mem_of_mem_generated, ``supportRatio_error_mass_tendsto_zero,
     ``exists_subsequence_cut_eq_tailJoins, ``parameterRatioAlgebra_le_complete]
    (standaloneFree := true)
  auditProof ``mem_completeParameterRatioAlgebra_iff_sSup
    [``parameterRatioAlgebra_restrictions, ``completeParameterRatioAlgebra_sSup_mem]
    (standaloneFree := true)
  auditProof ``nondividing
    [``paper_generatedAnchor,
     ``paper_zeroProjection,
     ``paper_unique_nondividing, ``existsUnique_geometricExtension,
     ``ContinuousLogic.CountableImaginaryFamily.paper_stationarity,
     ``ContinuousLogic.CountableImaginaryFamily.paper_nonforking_iff_nondividing, ``exists_parameterCoveringAnchor,
     ``sigmaBooleanEssentialRange, ``continuous_finiteBandLuxemburgNorm,
     ``abs_finiteBandLuxemburgNorm_sub_le, ``isStableRelation_finiteConnective,
     ``ContinuousLogic.noInfiniteOrderPatterns_continuousOn_pi,
     ``ContinuousLogic.IsStableRelation.precompose,
     ``ContinuousLogic.IsStableRelation.of_uniform_approximations]

end ConditionalKernelsPaper
