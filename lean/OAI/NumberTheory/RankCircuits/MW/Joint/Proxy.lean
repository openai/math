module
public import OAI.NumberTheory.RankCircuits.MW.Mill.Stairs
public import OAI.NumberTheory.RankCircuits.MW.Desk.Levy

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Tally Book Label Ticket IPred

set_option synthInstance.maxSize 4096
set_option autoImplicit false

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {B : Book C} {X : C.Obj} {I : NSA.Obj.{0}}

namespace Book.Label

def residual (a : B.Label X) (M : B.Ticket X) (U : X.Sub) :=
  (a.prod M.a).g (U.prod M.U ⊓ ((Hom.id X).copair M.f).ker) -
    (a.prod M.a).g ((⊥ : X.Sub).prod M.K) - B.slope * B.len U

@[legal] theorem legal_residual : Legal (@residual G _ C B) := by unfold residual; legal

theorem residual_eq (a : B.Label X) (M : B.Ticket X) (U : X.Sub) :
    a.residual M U =ₐ[B.r] a.d U - (a.cut U).m M := by
  have h := expand (a.cut U) M
  change _ =ₐ[B.r] a.d U + B.slope * B.len U -
    ((a.prod M.a).g (U.prod M.U ⊓ ((Hom.id X).copair M.f).ker) -
    (a.prod M.a).g ((⊥ : X.Sub).prod M.K)) at h
  unfold residual
  trop only [h]

end Book.Label

open Square Square.Curve
variable {κH : HX.Sig G} {H : HX G κH} {t : Roof G}
  {W : Curve C H t} {D : Desk W}
variable [C.Compact] [W.Graded]

section
variable {J : NSA.Obj.{3}} {Y : J → C.Obj} {A : ∀ i, D.book.Label (Y i)} {U : ∀ i, (Y i).Sub}

@[local rich] theorem twoway_book_len (hy : Petit Y) (hu : Richly U) :
    TwoWay (fun i => D.book.len (U i)) := by
  change TwoWay (fun i => D.len (U i)); rich

@[local rich] theorem reward_book_g (hy : Petit Y) (ha : Petit A) (hu : Richly U) :
    Reward (fun i => (A i).g (U i)) := by
  change ∀ i, D.Label (Y i) at A
  change Petit A at ha
  change Reward (fun i => (A i).deg (U i) + D.slope * D.len (U i))
  rich

@[local rich] theorem reward_residual {M : ∀ i, D.book.Ticket (Y i)}
    (hy : Petit Y) (ha : Petit A) (hm : Petit M) (hu : Richly U) :
    Reward (fun i => (A i).residual (M i) (U i)) := by unfold Label.residual; rich

end

attribute [local rich] twoway_book_len reward_residual

theorem Mill.refined_of_mask (z : Mill D.book X) (M : z.J → D.book.Ticket X)
    (pays : ∀ U, z.a.Cheap U → ∀ j,
      (z.a.cut U).m (M j) =ₐ[D.book.r] Scale.sum (fun i => z.fee i j U))
    (lm : Legal M := by legal) : z.Refined := by
  refine ⟨fun U => Scale.sum (fun j => z.a.residual (M j) U) / G.res (hcard z.J), ?_, ?_, ?_⟩
  · intro d δ; rich [(G.small_card_pos z.J).le]
  · intro U
    dsimp only; rw [← rexpect_unif (by legal)]
    focus_sum; intro j
    trop only [z.a.residual_eq (M j) U, m_nn (z.a.cut U) (M j)]
  · intro U u
    dsimp only; rw [← rexpect_unif (by legal)]
    unfold Mill.bid
    focus_sum +swap [avg (I := z.J)]; intro j
    trop only [z.a.residual_eq (M j) U, pays U u j]

end OAI.NumberTheory.RankCircuits.MW
