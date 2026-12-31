module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock

/-!
# Lock invariance at one axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock


variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {J : Type} [Finite J] {X : B.R.N} (L : T.Lock)

lemma actAt_incl (y : J) (x : (L.prod J).pred X) (g) (hg : g ∈ L.H) :
    T.actAt y (1,g) ((L.prodSub J).incl x) = (L.prodSub J).incl x := by
  classical
  let k : J → T.K := fun j => if j = y then g else 1
  have e : T.here y (1,g) = fun j => (1,k j) := by
    funext j
    by_cases h : j = y
    · simp [h,k]
    simp only [T.here_ne h, k, ite_eq_right h]
    rfl
  rw [T.actAt_eq, e]
  refine L.mem_prodSub.mp x.property k (fun j => ?_)
  by_cases h : j = y <;> simp [k,h,hg]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
