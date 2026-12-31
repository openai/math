module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bark
public import OAI.NumberTheory.Langlands.LatticeModifications.ClosedBall
public import OAI.NumberTheory.Langlands.AG.BranchGeometry
import OAI.NumberTheory.Langlands.AG.Diagonal
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.LatticeModifications.Transport

/-! A branch criterion in the standard chart. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {a : ℕ}
  {X : Space k} {A : CommAlgCat.{0} k}
variable {t u l m : ℕ∞} {B : CommAlgCat.{0} k}

namespace sap

open Langlands
open isoJet latSpace

variable (c : X ⟶ isoJet p k n E l)
  (hs : ∀ ⦃A⦄ (x : X A), (src ..).app (c.app x) = std p n E A)
  (ht : ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (x : X A), Commens ((tgt ..).app (c.app x)) (std p n E A))

variable [BM (Space k)] [Biv (Space k)] [ChowModelAPI k]
  [Good X] [PerfectLocal p X]

omit [Finite E] [Biv (Space k)] in
private lemma pqp (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (Y : Space k) [PerfectLocal p Y] [Good Y] : PerfectQP Y := by
  have := ChowModelAPI.zariski Y
  have := PerfectLocal.isPerfect p (X := Y)
  obtain ⟨Z,_,m,e⟩ := good_model p Y
  have := e.isIso
  exact ⟨p, inferInstance, ZeroCast.charP k p, inferInstance, Z, inferInstance, ⟨(asIso m).symm⟩⟩



variable [FringeLaw p k n] [BranchGeometryAPI k]
include hs ht

lemma branch (r : (a : ℕ∞) + a ≤ l)
    (ho : IsOpen (Set.range (ptMap (diagonal (clutch p k n σ a l))))) :
    Branch (pb.snd (clutch p k n σ a l) c) := by
  let B := ball p k n E a
  let T := X ×ₛ B.space
  let F := latSpace.F p k n 1 σ
  let M : T ⟶ _ := prod.snd ≫ B.ι
  let C : T ⟶ _ := prod.fst ≫ c
  have w {A} (x : T A) : Within a ((src ..).app (C.app x)) (M.app x) :=
    hs x.1 ▸ (Within.symm x.2.property)
  let L : T ⟶ latSpace p k n E :=
    ⟨fun x => carry _ _ (canCarry (w x) r), fun φ x =>
      (carry_congr (C.naturality ..) (M.naturality ..) _ _).trans (map_carry ..).symm⟩
  let D := tube L (M ≫ F) 0
  have : PerfectLocal p T := by unfold T B; infer_instance
  have g : ClosedImm D.ι := by
    refine tube_closed _ ?_
    intro A _ x
    have wl := within_carry (w x) (canCarry_src _) (canCarry (w x) r)
    rw [carry_src] at wl
    have wf := (w x).map (shrinkHom_F (d := 1) (σ := σ))
    rw [show (src ..).app (C.app x) = _ from hs x.1, F_std] at wf
    exact wl.commens.symm.trans ((ht x.1).trans wf.commens)
  let j := D.ι ≫ prod.fst
  let i : D.space ⟶ sap p k n σ a l :=
    (sub ..).lift (D.ι ≫ prod.lift C M) (fun x =>
      ⟨w _,canCarry (w _) r,Within.zero.mp x.property⟩)
  have sq : IsPullback i j (clutch ..) c := by
    refine isPullback_of_app rfl (fun _ _ _ e e' =>
      Subtype.ext (Prod.ext e' (Subtype.ext (congrArg (cell ..).app e)))) ?_
    rintro A ⟨⟨y,m⟩,s⟩ x e
    change y = c.app x at e
    subst y
    rcases s with ⟨h,_,g⟩
    exact ⟨⟨(x,⟨m,show Within a m (std p n E A) from hs x ▸ h.symm⟩),Within.zero.mpr g⟩,rfl,rfl⟩
  have jp := g.bproper.comp ((ball_proper ..).base (prod.isPullback ..).flip)
  have := jp.rep.source
  have : PerfectLocal p D.space := by unfold D; infer_instance
  refine BaseStable.factor Branch sq
    (Branch.of_criterion (pqp p _) (pqp p _) jp.uc ?_) (pb.isPullback ..) (𝟙 _) rfl
  rw [(diag_sq sq.w (fun h => sq.app_ext h)).flip.range_ptMap]
  exact ho.preimage (continuous_ptMap _)

end sap
end OAI.NumberTheory.Langlands.LatticeModifications
