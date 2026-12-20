/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.Flags.Batch
public import OAI.NumberTheory.RankCircuits.Flags.Prox
public import OAI.NumberTheory.RankCircuits.HPerm

/-! Batch stats and permutation isometries. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
set_option synthInstance.maxSize 2048

variable {g : Scale} {A : Arena g} {V : A.Obj}
variable {I J : NSA.Obj.{0}} [HFinite I] [Nonempty I] [g.Small I]
variable [HFinite J] [Nonempty J] [g.Small J]

namespace Pt

variable (X Y : (V.batch I).Pt) (a : g.R)

theorem batch_tr : X.tr = ravg fun i => (X.atIdx i).tr := rfl

theorem batch_owe :
    X.owe Y a = ravg fun i => (X.atIdx i).owe (Y.atIdx i) a := by
  rw [owe,batch_tr,batch_tr,← ravg_sub.{0}]
  · rfl
  all_goals legal

theorem batch_d₁ : X.d₁ Y = ravg fun i => (X.atIdx i).d₁ (Y.atIdx i) := by
  rw [d₁,batch_owe,batch_owe,← ravg_add.{0}]
  · rfl
  all_goals legal

theorem batch_norm_sq : X.norm ^ 2 = ravg fun i => (X.atIdx i).norm ^ 2 := by
  simp_rw [← pair_self]
  exact X.batch_pair X

theorem batch_d_sq : X.d Y ^ 2 = ravg fun i => (X.atIdx i).d (Y.atIdx i) ^ 2 := by
  simp_rw [d_sq]
  rw [batch_norm_sq,batch_norm_sq,batch_pair, ← ravg_mul.{0}, ← ravg_add.{0}, ← ravg_sub.{0}]
  all_goals legal


theorem batch_tail_sq :
    X.tail Y a ^ 2 = ravg fun i => (X.atIdx i).tail (Y.atIdx i) a ^ 2 :=
  batch_d_sq (X.shift a ⊔ Y) Y

end Pt

namespace Obj

def shuffleMap (e : HEquiv I J) (x : (V.batch I).Pt) : (V.batch J).Pt :=
  V.pack (fun j => x.atIdx (hsymm e j)) (by legal)

/-- Forward reindex. -/
def shuffle (V : A.Obj) (e : HEquiv I J) : (V.batch I).Iso (V.batch J) where
  toFun := shuffleMap e
  invFun := shuffleMap (hsymm e)
  legal_to := by unfold shuffleMap; legal
  legal_inv := by unfold shuffleMap; legal
  rich_to := by unfold shuffleMap; rich
  rich_inv := by unfold shuffleMap; rich
  left_inv := by exact fun x => Pt.batch_ext _ _ (by simp [shuffleMap])
  right_inv := by exact fun x => Pt.batch_ext _ _ (by simp [shuffleMap])
  embeds := {
    const := fun _ => rfl
    mono := fun _ _ h j => h (hsymm e j)
    d := by
      intro x y
      apply (sq_eq_sq₀ (Pt.d_nonneg ..) (Pt.d_nonneg ..)).mp
      rw [ Pt.batch_d_sq, Pt.batch_d_sq]
      exact ravg_reindex (f:=fun i => (x.atIdx i).d (y.atIdx i) ^ 2) (hsymm e) (by legal) (HEquiv.equiv (hsymm e)).bijective (by legal)
  }

@[simp] theorem atIdx_shuffle (e : HEquiv I J) (x : (V.batch I).Pt) (j : J) :
    (V.shuffle e x).atIdx j = x.atIdx (hsymm e j) := rfl

@[legal] theorem legal_shuffle :
    Legal (fun (V : A.Obj) (e : HEquiv I J) => V.shuffle e) := by
  legal_intro K v hv e he
  apply Iso.plot <;> dsimp only [shuffle] <;> unfold shuffleMap <;> rich

end Obj


end OAI.NumberTheory.RankCircuits.Arena
