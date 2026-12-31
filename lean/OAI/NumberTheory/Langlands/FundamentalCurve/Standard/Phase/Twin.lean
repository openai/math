module

public import OAI.NumberTheory.Langlands.ED.Framed.Pull

/-!
# A binary framed point
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ED

variable {k : Type} [Field k]
variable {R A : Type} [CommRing R] [Algebra k R] [Ring A] [Algebra k A]

def twinHom (ρ : R →ₐ[k] A) {u : A} (i : IsIdempotentElem u) (c : ∀ r, Commute u (ρ r)) :
    (R × R) →ₐ[k] A where
  toFun x := ρ x.1 * u + ρ x.2 * (1 - u)
  map_one' := by simp
  map_mul' := by
    rintro ⟨x,y⟩ ⟨z,w⟩
    simp only [Prod.fst_mul, Prod.snd_mul,map_mul,mul_sub,mul_one,add_mul,mul_add,sub_mul]
    simp only [mul_assoc,(c z).left_comm,(c w).left_comm,(c w).eq,i.eq]
    abel
  map_zero' := by simp
  map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,map_add,add_mul]; abel
  commutes' x := by
    change ρ (algebraMap k R x) * _ + ρ (algebraMap k R x) * _ = _
    rw [← mul_add, add_sub_cancel, mul_one, ρ.commutes]

lemma twinHom_apply (ρ : R →ₐ[k] A) {u : A} (i : IsIdempotentElem u) (c) x :
    twinHom ρ i c x = u * ρ x.1 + (1 - u) * ρ x.2 := by
  rw [(c x.1).eq, ((Commute.one_left _).sub_left (c x.2)).eq]
  rfl

variable [Division] [Algebra K0 k] {d : Type} [Fintype d]

def pairFrame (a b : Framed k d R) : Framed k d (R × R) where
  eval x := (a.eval x,b.eval x)
  eval_id W := Prod.ext (a.eval_id W) (b.eval_id W)
  eval_comp x y := Prod.ext (a.eval_comp x y) (b.eval_comp x y)
  eval_add x y := Prod.ext (a.eval_add x y) (b.eval_add x y)
  eval_smul x y := Prod.ext (a.eval_smul x y) (b.eval_smul x y)
  coprime W x :=
    let ⟨i,j,k⟩ := a.coprime W x
    let ⟨u,v,w⟩ := b.coprime W x
    ⟨(i,u),(j,v),Prod.ext k w⟩

def twinFrame [Division.Laws] (a : Framed k d R) :=
  pairFrame a (a.pull 0)

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
