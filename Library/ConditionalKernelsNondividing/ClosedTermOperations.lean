import ConditionalKernelsNondividing.ClosedTermIsometry

/-! Actual term operations and their limits preserve addition, rational
scalar multiplication and lattice absolute values in the closed ambient
term correspondence. No fixed syntactic output ball is assumed. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open BanachLatticeTheory.ClosedBallModel (scalarRadius scalarRadius_bound)
open scoped Topology

noncomputable section

universe u v

variable {parameters : LanguageParameters} {m : ℕ} {Γ : Context (nakanoSignature parameters) m}

def ambientTermZero (Γ : Context (nakanoSignature parameters) m) : AmbientTermIndex Γ :=
  ⟨1, .func (.zero 1) (fun i => Fin.elim0 i)⟩

def ambientTermAdd (t u : AmbientTermIndex Γ) : AmbientTermIndex Γ :=
  let R := t.1 + u.1
  let t' : Term (nakanoSignature parameters) Γ R :=
    .func (.inclusion (show t.1 ≤ R from Nat.le_add_right t.1.val u.1.val)) (fun _ => t.2)
  let u' : Term (nakanoSignature parameters) Γ R :=
    .func (.inclusion (show u.1 ≤ R from Nat.le_add_left u.1.val t.1.val)) (fun _ => u.2)
  let args : ∀ i : Fin 2, Term (nakanoSignature parameters) Γ (![R, R] i) :=
    Fin.cons t' (Fin.cons u' (fun i => Fin.elim0 i))
  ⟨R + R, .func (.add R) args⟩

def ambientTermRatSmul (c : ℚ) (t : AmbientTermIndex Γ) : AmbientTermIndex Γ :=
  ⟨scalarRadius c t.1, .func (.smul c t.1 (scalarRadius c t.1) (scalarRadius_bound c t.1))
    (fun _ => t.2)⟩

def ambientTermAbs (t : AmbientTermIndex Γ) : AmbientTermIndex Γ :=
  ⟨t.1, .func (.abs t.1) (fun _ => t.2)⟩

variable {Ω : Type u} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  (hp : parameters.Compatible p)
  (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)

theorem ambientTermValue_zero : ambientTermValue hp a (ambientTermZero Γ) = 0 := rfl

theorem ambientTermValue_add (t u : AmbientTermIndex Γ) :
    ambientTermValue hp a (ambientTermAdd t u) = ambientTermValue hp a t + ambientTermValue hp a u := rfl

theorem ambientTermValue_ratSmul (c : ℚ) (t : AmbientTermIndex Γ) :
    ambientTermValue hp a (ambientTermRatSmul c t) = (c : ℝ) • ambientTermValue hp a t := rfl

theorem ambientTermValue_abs (t : AmbientTermIndex Γ) :
    ambientTermValue hp a (ambientTermAbs t) = |ambientTermValue hp a t| := rfl

theorem exists_seq_ambientTerms_of_mem_closedAmbientTermValues
    (z : p.Space μ) (hz : z ∈ closedAmbientTermValues hp a) :
    ∃ t : ℕ → AmbientTermIndex Γ,
      Tendsto (fun n => ambientTermValue hp a (t n)) atTop (𝓝 z) := by
  obtain ⟨values, hvalues, hlim⟩ := mem_closure_iff_seq_limit.mp hz
  choose t ht using hvalues
  exact ⟨t, by simpa only [ht] using hlim⟩

theorem mem_closedAmbientTermValues_of_tendsto
    (t : ℕ → AmbientTermIndex Γ) (z : p.Space μ)
    (hlim : Tendsto (fun n => ambientTermValue hp a (t n)) atTop (𝓝 z)) :
    z ∈ closedAmbientTermValues hp a := by
  apply isClosed_closure.mem_of_tendsto hlim
  exact Eventually.of_forall fun n => subset_closure ⟨t n, rfl⟩

theorem closedAmbientTermValues_zero_mem : (0 : p.Space μ) ∈ closedAmbientTermValues hp a :=
  subset_closure ⟨ambientTermZero Γ, rfl⟩

theorem closedAmbientTermValues_add_mem {z w : p.Space μ}
    (hz : z ∈ closedAmbientTermValues hp a) (hw : w ∈ closedAmbientTermValues hp a) :
    z + w ∈ closedAmbientTermValues hp a := by
  obtain ⟨t, ht⟩ := exists_seq_ambientTerms_of_mem_closedAmbientTermValues hp a z hz
  obtain ⟨s, hs⟩ := exists_seq_ambientTerms_of_mem_closedAmbientTermValues hp a w hw
  apply mem_closedAmbientTermValues_of_tendsto hp a (fun n => ambientTermAdd (t n) (s n))
  simpa only [ambientTermValue_add] using ht.add hs

theorem closedAmbientTermValues_ratSmul_mem {z : p.Space μ}
    (hz : z ∈ closedAmbientTermValues hp a) (c : ℚ) :
    (c : ℝ) • z ∈ closedAmbientTermValues hp a := by
  obtain ⟨t, ht⟩ := exists_seq_ambientTerms_of_mem_closedAmbientTermValues hp a z hz
  apply mem_closedAmbientTermValues_of_tendsto hp a (fun n => ambientTermRatSmul c (t n))
  simpa only [ambientTermValue_ratSmul] using ht.const_smul (c : ℝ)

theorem closedAmbientTermValues_abs_mem {z : p.Space μ}
    (hz : z ∈ closedAmbientTermValues hp a) : |z| ∈ closedAmbientTermValues hp a := by
  obtain ⟨t, ht⟩ := exists_seq_ambientTerms_of_mem_closedAmbientTermValues hp a z hz
  apply mem_closedAmbientTermValues_of_tendsto hp a (fun n => ambientTermAbs (t n))
  simpa only [ambientTermValue_abs] using
    (GurarijBanachLattice.lipschitzWith_latticeAbs.continuous.tendsto _).comp ht

variable {Y : Type v} [MeasurableSpace Y] {q : Exponent Y} {ν : Measure Y}
  (hq : parameters.Compatible q)
  (b : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ)
  (hbase : ∀ φ : Formula (nakanoSignature parameters) Γ, φ.IsQuantifierFree →
    φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure b =
      φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure a)

theorem closedAmbientTermMap_zero :
    (closedAmbientTermMap hp hq a b hbase ⟨0, closedAmbientTermValues_zero_mem hp a⟩).1 = 0 :=
  closedAmbientTermMap_term hp hq a b hbase (ambientTermZero Γ)

theorem closedAmbientTermMap_add (z w : ClosedTermCarrier hp a) :
    (closedAmbientTermMap hp hq a b hbase
      ⟨z.1 + w.1, closedAmbientTermValues_add_mem hp a z.property w.property⟩).1 =
      (closedAmbientTermMap hp hq a b hbase z).1 + (closedAmbientTermMap hp hq a b hbase w).1 := by
  obtain ⟨t, ht, ht', _⟩ := closedAmbientTermMap_spec hp hq a b hbase z
  obtain ⟨s, hs, hs', _⟩ := closedAmbientTermMap_spec hp hq a b hbase w
  apply closedAmbientTermMap_eq_of_paired_limits hp hq a b hbase _ _
    (fun n => ambientTermAdd (t n) (s n))
  · simpa only [ambientTermValue_add] using ht.add hs
  · simpa only [ambientTermValue_add] using ht'.add hs'

theorem closedAmbientTermMap_ratSmul (z : ClosedTermCarrier hp a) (c : ℚ) :
    (closedAmbientTermMap hp hq a b hbase
      ⟨(c : ℝ) • z.1, closedAmbientTermValues_ratSmul_mem hp a z.property c⟩).1 =
      (c : ℝ) • (closedAmbientTermMap hp hq a b hbase z).1 := by
  obtain ⟨t, ht, ht', _⟩ := closedAmbientTermMap_spec hp hq a b hbase z
  apply closedAmbientTermMap_eq_of_paired_limits hp hq a b hbase _ _
    (fun n => ambientTermRatSmul c (t n))
  · simpa only [ambientTermValue_ratSmul] using ht.const_smul (c : ℝ)
  · simpa only [ambientTermValue_ratSmul] using ht'.const_smul (c : ℝ)

theorem closedAmbientTermMap_abs (z : ClosedTermCarrier hp a) :
    (closedAmbientTermMap hp hq a b hbase
      ⟨|z.1|, closedAmbientTermValues_abs_mem hp a z.property⟩).1 =
      |(closedAmbientTermMap hp hq a b hbase z).1| := by
  obtain ⟨t, ht, ht', _⟩ := closedAmbientTermMap_spec hp hq a b hbase z
  apply closedAmbientTermMap_eq_of_paired_limits hp hq a b hbase _ _
    (fun n => ambientTermAbs (t n))
  · simpa only [ambientTermValue_abs] using
      (GurarijBanachLattice.lipschitzWith_latticeAbs.continuous.tendsto _).comp ht
  · simpa only [ambientTermValue_abs] using
      (GurarijBanachLattice.lipschitzWith_latticeAbs.continuous.tendsto _).comp ht'

end
end ConditionalKernelsNondividing
