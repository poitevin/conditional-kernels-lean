import ContinuousLogic.Elementary.StrongHomogeneity
import ContinuousLogic.Completion
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Complete-target return from a dense partial elementary map. A small
dense source presentation suffices; its metric completion need not have
small cardinality. -/

namespace ContinuousLogic.CarrierSubsetPartialMap

open Set

noncomputable section

universe v

variable {L : Signature.{0, 0, 0}} {M N : Structure.{0, 0, 0, v} L}

/-- A formula-value partial elementary map defined densely in each sort
extends to a genuine elementary embedding into a complete target. -/
theorem exists_elementaryEmbedding_of_dense_domain
    (p : CarrierSubsetPartialMap M.toPrestructure N.toPrestructure)
    [∀ r, CompleteSpace (N.Carrier r)]
    (hdense : ∀ r, Dense {x : M.Carrier r | (⟨r, x⟩ : TotalCarrier M.toPrestructure) ∈ p.domain}) :
    ∃ e : ElementaryEmbedding M.toPrestructure N.toPrestructure,
      ∀ r x (hx : (⟨r, x⟩ : TotalCarrier M.toPrestructure) ∈ p.domain),
        e r x = p.target r (p.nameOfMem r x hx) := by
  letI (r : L.SortType) : T0Space (N.Carrier r) :=
    ⟨fun {_ _} h => N.eq_of_nndist_eq_zero <| NNReal.coe_eq_zero.mp <| by
      rw [← dist_nndist]
      exact Metric.inseparable_iff.mp h⟩
  let D (r : L.SortType) :=
    {x : M.Carrier r // (⟨r, x⟩ : TotalCarrier M.toPrestructure) ∈ p.domain}
  let f (r : L.SortType) (x : D r) := p.target r (ULift.up x)
  have hinc (r : L.SortType) : Isometry (Subtype.val : D r → M.Carrier r) :=
    isometry_subtype_coe
  have hd (r : L.SortType) : DenseRange (Subtype.val : D r → M.Carrier r) := by
    simpa only [DenseRange, Subtype.range_coe_subtype] using hdense r
  have hf (r : L.SortType) : Isometry (f r) := by
    rw [isometry_iff_nndist_eq]
    intro x y
    let Γ : Context L 2 := fun _ => r
    let names : Assignment p.Names Γ :=
      Fin.cons (ULift.up x) (Fin.cons (ULift.up y) (fun i => Fin.elim0 i))
    let φ : Formula L Γ := .distance (.variable (.ofIndex 0)) (.variable (.ofIndex 1))
    have h := p.sameType φ names
    have hn : normalizedDistance M.toPrestructure r x.1 y.1 =
        normalizedDistance N.toPrestructure r (f r x) (f r y) := by
      simpa only [φ, names, Formula.realize, Term.realize, Context.Variable.lookup,
        Fin.cons_zero, Fin.cons_succ, f, Γ] using h
    exact ((normalizedDistance_eq_iff_nndist_eq M.toPrestructure N.toPrestructure r
      x.1 y.1 (f r x) (f r y)).mp hn).symm
  let extended (r : L.SortType) : M.Carrier r → N.Carrier r :=
    IsDenseInducing.extend ((hinc r).isUniformInducing.isDenseInducing (hd r)) (f r)
  have hc (r : L.SortType) : Continuous (extended r) :=
    (uniformContinuous_uniformly_extend (hinc r).isUniformInducing (hd r)
      (hf r).uniformContinuous).continuous
  have hext (r : L.SortType) (x : D r) : extended r x.1 = f r x :=
    uniformly_extend_of_ind (hinc r).isUniformInducing (hd r) (hf r).uniformContinuous x
  have hsame : ParameterInterpretationsHaveSameType M.toPrestructure N.toPrestructure
      (fun _ x => x) extended := by
    intro n Γ φ x
    have hassign : DenseRange (fun a : ∀ i : Fin n, D (Γ i) => fun i => (a i).1) :=
      DenseRange.piMap (fun i => hd (Γ i))
    have hmap : Continuous (fun a : M.toPrestructure.Assignment Γ =>
        fun i => extended (Γ i) (a i)) :=
      continuous_pi (fun i => (hc (Γ i)).comp (continuous_apply i))
    have heq := hassign.equalizer
      (φ.realize_uniformContinuous M.toPrestructure).continuous
      ((φ.realize_uniformContinuous N.toPrestructure).continuous.comp hmap) (by
        funext a
        have ha : (fun i => extended (Γ i) (a i).1) = fun i => f (Γ i) (a i) := by
          funext i
          exact hext (Γ i) (a i)
        change φ.realize M.toPrestructure (fun i => (a i).1) =
          φ.realize N.toPrestructure (fun i => extended (Γ i) (a i).1)
        rw [ha]
        exact p.sameType φ (fun i => ULift.up (a i)))
    exact congrFun heq x
  refine ⟨elementaryEmbeddingOfParameterSameType M N extended hsame, ?_⟩
  intro r x hx
  exact hext r ⟨x, hx⟩

/-- Saturation extends a small parameter correspondence across a source
with a small dense presentation. The source's whole carrier is unbounded. -/
theorem exists_elementaryEmbedding_of_small_dense_presentation
    [∀ r, CompleteSpace (N.Carrier r)]
    {κ : Cardinal.{v}} (hsat : IsSaturated N.toPrestructure κ)
    (hinfinite : Cardinal.aleph0 ≤ κ)
    {Names DenseNames : L.SortType → Type v}
    (source : ∀ r, Names r → M.Carrier r)
    (target : ∀ r, Names r → N.Carrier r)
    (hsame : ParameterInterpretationsHaveSameType M.toPrestructure N.toPrestructure source target)
    (hparams : Cardinal.mk (Σ r, Names r) < κ)
    (dense : ∀ r, DenseNames r → M.Carrier r) (hdense : ∀ r, DenseRange (dense r))
    (hsmall : Cardinal.mk (Σ r, DenseNames r) < κ) :
    ∃ e : ElementaryEmbedding M.toPrestructure N.toPrestructure,
      ∀ r x, e r (source r x) = target r x := by
  let initial := ofParameterSameType source target hsame
  let code (x : Σ r, Names r ⊕ DenseNames r) : TotalCarrier M.toPrestructure :=
    ⟨x.1, Sum.elim (source x.1) (dense x.1) x.2⟩
  let S := Set.range code
  have hS : initial.domain ⊆ S := by
    rintro ⟨r, x⟩ ⟨name, hname⟩
    exact ⟨⟨r, .inl name⟩, congrArg (Sigma.mk r) hname⟩
  have hcode : Cardinal.mk (Σ r, Names r ⊕ DenseNames r) < κ := by
    rw [Cardinal.mk_congr (Equiv.sigmaSumDistrib Names DenseNames)]
    simp only [Cardinal.mk_sum, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinfinite hparams hsmall
  have hcard : Cardinal.mk (ULift.{v} S) < κ := by
    simpa only [Cardinal.mk_uLift, Cardinal.lift_id] using
      (Cardinal.mk_range_le (f := code)).trans_lt hcode
  obtain ⟨final, hextends, hfinal⟩ := initial.exists_extension_with_domain hsat S hS hcard
  have hfinalDense (r : L.SortType) :
      Dense {x : M.Carrier r | (⟨r, x⟩ : TotalCarrier M.toPrestructure) ∈ final.domain} := by
    apply (hdense r).mono
    rintro x ⟨name, rfl⟩
    rw [hfinal]
    exact ⟨⟨r, .inr name⟩, rfl⟩
  obtain ⟨e, he⟩ := final.exists_elementaryEmbedding_of_dense_domain hfinalDense
  refine ⟨e, ?_⟩
  intro r x
  have hi := ofParameterSameType_source_mem source target hsame r x
  rw [he r (source r x) (hextends.domain_subset hi)]
  exact (target_nameOfMem_eq_of_extends hextends r (source r x) hi
    (hextends.domain_subset hi)).trans (ofParameterSameType_target source target hsame r x)

end
end ContinuousLogic.CarrierSubsetPartialMap
