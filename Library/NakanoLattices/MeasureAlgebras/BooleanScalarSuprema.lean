import NakanoFoundations.CutData
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Integer endpoints and countable suprema of rational cuts on the original Boolean algebra. -/

namespace NakanoLattices

open Set

noncomputable section

set_option autoImplicit false

variable {C : Type*} [BooleanAlgebra C]

/-- Rounded rational cuts with the two integer endpoint tests construct the original scalar. -/
def scalarOfRoundedCuts (cut : ℚ → C)
    (hround : ∀ r, IsLUB (range (fun s : {s : ℚ // r < s} => cut s.1)) (cut r))
    (hpos : IsGLB (range fun n : ℕ => cut (n + 1 : ℚ)) ⊥)
    (hneg : IsLUB (range fun n : ℕ => cut (-(n + 1 : ℚ))) ⊤) :
    IntrinsicRationalScalar C ⊥ ⊤ := by
  have hanti : Antitone cut := by
    intro r s hrs
    rcases hrs.eq_or_lt with rfl | hrs
    · exact le_rfl
    · exact (hround r).1 (mem_range_self (⟨s, hrs⟩ : {t : ℚ // r < t}))
  exact ⟨cut, hanti, hround,
    ⟨fun _ _ => le_top, fun _ hd => hneg.2 (fun _ ⟨n, hn⟩ => hn ▸ hd (mem_range_self _))⟩,
    ⟨fun _ _ => bot_le, fun _ hd => hpos.2 (fun _ ⟨n, hn⟩ => hn ▸ hd (mem_range_self _))⟩⟩

/-- Conversely the integer endpoints already test exhaustion and finiteness. -/
theorem scalar_integerEndpoints (f : IntrinsicRationalScalar C ⊥ ⊤) :
    IsGLB (range fun n : ℕ => f.cut (n + 1 : ℚ)) ⊥ ∧
      IsLUB (range fun n : ℕ => f.cut (-(n + 1 : ℚ))) ⊤ := by
  constructor
  · refine ⟨fun _ _ => bot_le, fun d hd => f.finite.2 ?_⟩
    rintro _ ⟨r, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_gt r
    exact (hd (mem_range_self n)).trans
      (f.antitone_cut (hn.le.trans (le_add_of_nonneg_right zero_le_one)))
  · refine ⟨fun _ _ => le_top, fun d hd => f.exhaustive.2 ?_⟩
    rintro _ ⟨r, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (-r)
    exact (f.antitone_cut (neg_le.mp ((hn.le.trans
      (le_add_of_nonneg_right zero_le_one)) : -r ≤ (n + 1 : ℚ)))).trans (hd (mem_range_self n))

variable (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

include hcSup in
/-- If the upper integer tails have meet bottom, their coordinatewise join of
rational cuts defines the supremum on the original algebra. -/
theorem exists_booleanScalar_isLUB_of_integerTails (f : ℕ → S)
    (htail : IsGLB (range fun n : ℕ => cSup (fun i => (f i).cut (n + 1 : ℚ))) ⊥) :
    ∃ w : S, IsLUB (range f) w ∧ ∀ q : ℚ, w.cut q = cSup (fun i => (f i).cut q) := by
  let a (q : ℚ) := cSup (fun i => (f i).cut q)
  have ha (q : ℚ) := hcSup (fun i => (f i).cut q)
  have hi (q : ℚ) (i : ℕ) : (f i).cut q ≤ a q := (ha q).1 (mem_range_self i)
  have hr (q : ℚ) : IsLUB (range (fun s : {s : ℚ // q < s} => a s.1)) (a q) := by
    constructor
    · rintro _ ⟨s, rfl⟩
      apply (ha s.1).2
      rintro _ ⟨i, rfl⟩
      exact ((f i).antitone_cut s.2.le).trans (hi q i)
    · intro d hd
      apply (ha q).2
      rintro _ ⟨i, rfl⟩
      apply ((f i).rounded q).2
      rintro _ ⟨s, rfl⟩
      exact (hi s.1 i).trans (hd (mem_range_self s))
  have hneg : IsLUB (range fun n : ℕ => a (-(n + 1 : ℚ))) ⊤ := by
    refine ⟨fun _ _ => le_top, fun d hd => (scalar_integerEndpoints (f 0)).2.2 ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hi (-(n + 1 : ℚ)) 0).trans (hd (mem_range_self n))
  let w := scalarOfRoundedCuts a hr htail hneg
  refine ⟨w, ⟨?_, ?_⟩, fun _ => rfl⟩
  · rintro _ ⟨i, rfl⟩ q
    exact hi q i
  · intro z hz q
    apply (ha q).2
    rintro _ ⟨i, rfl⟩
    exact hz (mem_range_self i) q

end
end NakanoLattices
