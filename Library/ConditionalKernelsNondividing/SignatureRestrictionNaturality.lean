import ConditionalKernelsNondividing.DefinableExpansionTypes

/-! Language restriction commutes with actual reindexing of the named
parameters, on ALL complete types, by density of realized types. -/

namespace ContinuousLogic.SignatureMorphism

open CompleteTypeSpace

noncomputable section

universe u v w u' v' w' x z z'

variable {L : Signature.{u, v, w}} {K : Signature.{u', v', w'}}
  (I : SignatureMorphism L K) (M : Prestructure.{u', v', w', x} K)
  {Names : K.SortType → Type z} {Small : K.SortType → Type z'}
  (inc : ∀ s, Small s → Names s) (parameter : ∀ s, Names s → M.Carrier s)
  {n : ℕ} {Γ : Context L n}

/-- Restricting the language and then the parameters gives exactly the
same actual complete type as doing those operations in the other order.
This includes the maps selecting one copy from a whole copied family. -/
theorem restrictType_parameterRestriction
    (q : CompleteTypeSpace M parameter (I.sort ∘ Γ)) :
    I.restrictType M (fun _ a => a) (fun s a => parameter s (inc s a))
        (parameterRestriction inc M parameter q) =
      parameterRestriction (fun s a => inc (I.sort s) a) (I.reduct M)
        (fun s a => parameter (I.sort s) a)
        (I.restrictType M (fun _ a => a) parameter q) := by
  let F (t : CompleteTypeSpace M parameter (I.sort ∘ Γ)) :=
    I.restrictType M (fun _ a => a) (fun s a => parameter s (inc s a))
      (parameterRestriction inc M parameter t)
  let G (t : CompleteTypeSpace M parameter (I.sort ∘ Γ)) :=
    parameterRestriction (fun s a => inc (I.sort s) a) (I.reduct M)
      (fun s a => parameter (I.sort s) a) (I.restrictType M (fun _ a => a) parameter t)
  have hF : Continuous F :=
    (I.continuous_restrictType (Γ := Γ) M (fun _ a => a) (fun s a => parameter s (inc s a))).comp
      (continuous_parameterRestriction (domain := I.sort ∘ Γ) inc M parameter)
  have hG : Continuous G :=
    (continuous_parameterRestriction (domain := Γ) (fun s a => inc (I.sort s) a)
      (I.reduct M) (fun s a => parameter (I.sort s) a)).comp
        (I.continuous_restrictType (Γ := Γ) M (fun _ a => a) parameter)
  refine (denseRange_realizedType (domain := I.sort ∘ Γ) M parameter).induction_on q
    (p := fun t => F t = G t) (isClosed_eq hF hG) ?_
  intro a
  simp only [F, G, parameterRestriction_realizedType, I.restrictType_realizedType]

end
end ContinuousLogic.SignatureMorphism
