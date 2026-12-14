import ConditionalKernelsNondividing.IntrinsicBooleanScalarMap
import ConditionalKernelsNondividing.IntrinsicRealCuts

/-! Arbitrary Boolean homomorphism transport for the LITERAL ALL REAL
cut formulation, not only the equivalent rational-cut presentation. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Set

noncomputable section

variable {C D : Type*} [BooleanAlgebra C] [BooleanAlgebra D]

/-- Postcomposition constructs an ACTUAL full-real-cut scalar.
Real-threshold rounding and both finite endpoints are derived. -/
def intrinsicRealScalarMap (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j)
    (f : IntrinsicRealScalar C ⊥ ⊤) : IntrinsicRealScalar D ⊥ ⊤ where
  cut a := j (f.cut a)
  antitone_cut := hj.mono.comp_antitone f.antitone_cut
  rounded a := by
    simpa only [← range_comp, Function.comp_def] using hj (f.rounded a)
  exhaustive := by
    simpa only [← range_comp, Function.comp_def, map_top] using hj f.exhaustive
  finite := by
    simpa only [← range_comp, Function.comp_def, map_bot] using
      booleanHom_rightOrdContinuous j hj f.finite

@[simp] theorem intrinsicRealScalarMap_cut (j : BoundedLatticeHom C D)
    (hj : LeftOrdContinuous j) (f : IntrinsicRealScalar C ⊥ ⊤) (a : ℝ) :
    (intrinsicRealScalarMap j hj f).cut a = j (f.cut a) := rfl

/-- The rational and manuscript full-real presentations carry EXACTLY
the same induced map; neither scalar map is supplied as an assumption. -/
theorem intrinsicRealScalarMap_toRational (j : BoundedLatticeHom C D)
    (hj : LeftOrdContinuous j) (f : IntrinsicRealScalar C ⊥ ⊤) :
    (intrinsicRealScalarMap j hj f).toRational = intrinsicScalarMap j hj f.toRational :=
  IntrinsicRationalScalar.ext fun _ => rfl

theorem intrinsicRealScalarMap_comp {E : Type*} [BooleanAlgebra E]
    (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j)
    (k : BoundedLatticeHom D E) (hk : LeftOrdContinuous k)
    (f : IntrinsicRealScalar C ⊥ ⊤) :
    intrinsicRealScalarMap (k.comp j) (hk.comp hj) f =
      intrinsicRealScalarMap k hk (intrinsicRealScalarMap j hj f) :=
  IntrinsicRealScalar.ext_rat fun _ => rfl

/-- The constructed FULL real cuts in arbitrary given event
representations commute with the same intrinsic Boolean scalar map. -/
theorem intrinsicRealScalarMap_representation
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) (ν : Measure Y)
    (e : C ≃o MeasureAlgebra μ) (d : D ≃o MeasureAlgebra ν)
    (he0 : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
    (he1 : e ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)
    (hd0 : d ⊥ = MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty)
    (hd1 : d ⊤ = MeasureAlgebra.ofSet ν univ MeasurableSet.univ)
    (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j)
    (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicRealScalar ν d hd0 hd1 (intrinsicScalarMap j hj f) =
      intrinsicRealScalarMap j hj (intrinsicRealScalar μ e he0 he1 f) := by
  apply IntrinsicRealScalar.ext_rat
  intro q
  change intrinsicRealCut ν d hd0 hd1 (intrinsicScalarMap j hj f) (q : ℝ) =
    j (intrinsicRealCut μ e he0 he1 f (q : ℝ))
  rw [intrinsicRealCut_rat, intrinsicRealCut_rat]
  rfl

end
end ConditionalKernelsNondividing
