module

public import OAI.NumberTheory.Langlands.LatticeModifications.Arbor
public import OAI.NumberTheory.Langlands.LatticeModifications.SapBranch
import OAI.NumberTheory.Langlands.LatticeModifications.Actor
public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasStandard
import OAI.NumberTheory.Langlands.LatticeModifications.Pullback
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLevels
import OAI.NumberTheory.Langlands.AG.GD.Action.ActionProp
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.LatticeModifications.Distance

/-! The branch property of marker pieces. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Langlands
open Langlands.AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {a : ℕ}
  {X : Space k} {A : CommAlgCat.{0} k}
variable {B : CommAlgCat.{0} k}

variable {w : List (Step n E)} {f : X ⟶ marked p k σ w}
lemma returnLeg.lower_zar {l m : ℕ∞} (i o : X ⟶ latSpace p k n E) (e : l ≤ m) :
    ZarSurj (lower w i o e) := by
  intro A x
  refine (isoJet.lower_zarSurj e ((clutch ..).app x)).mono ?_
  rintro B φ ⟨c,hc⟩
  obtain ⟨y,-,g⟩ := (isPullback_lower w i o e).exists_app c _
    (hc.trans ((clutch ..).naturality φ x).symm)
  exact ⟨y,g⟩

namespace uBranch

private lemma by_ooze {l : ℕ∞}
    [LangAPI k] [TargetLocal (k := k) FiniteMap]
    {t : ℕ} (ht : 0 < (t : ℕ∞)) (r : (t : ℕ∞) + a + a ≤ l)
    (c : X ⟶ isoJet p k n E l) (h : Branch (pb.snd (sap.clutch p k n σ a l) c)) :
    Branch (pb.snd (oak.clutch p k n σ a t l) c) := by
  obtain ⟨f,e⟩ := oak.ooze_geo p k n σ ht r
  have u : Branch (oak.ooze p k n σ a t l) := ⟨f,e.etale_diag⟩
  have sq := pb.isPullback (sap.clutch p k n σ a l) c
  have b := pb.isPullback (oak.ooze p k n σ a t l) (pb.fst (sap.clutch ..) c)
  exact BaseStable.factor Branch (b.paste_vert sq) ((u.base b).comp h)
    (pb.isPullback ..) (𝟙 _) rfl

variable (p k σ w) in
omit [Finite E] in
private lemma clutch_near {l : ℕ∞} (x : uAtlas.std p k σ w l A) :
    let c := ((returnLeg.clutch ..).app ((pb.fst ..).app x))
    (isoJet.src ..).app c = latSpace.std p n E A ∧
      Commens ((isoJet.tgt ..).app c) (latSpace.std p n E A) := by
  rcases x with ⟨⟨x,_⟩,hx⟩
  change x.base = latSpace.std p n E A at hx
  refine ⟨x.start.trans hx,?_⟩
  have h := chain.near x.path
  rw [x.src,hx,latSpace.F_std,← x.finish] at h
  exact h.commens.symm

variable [IntegralLang p n E] [LangAPI k] [TargetLocal (k := k) FiniteMap]
  [PostmarkAPI p k n E] [FringeLaw p k n]
  [BranchGeometryAPI k] [TargetLocal (k := k) Branch]
  [BM (Space k)] [Biv (Space k)] [ChowModelAPI k]
variable {t : ℕ}
  (bu : ∀ l : ℕ, BRep (uAtlas.foot p k σ w l))
include bu

private lemma high {l b : ℕ} (r : MarkRange w a t l)
    (hb : 0 < (b : ℕ∞)) (be : (b : ℕ∞) + a + a ≤ l)
    (e : ((a+a : ℕ) : ℕ∞) + ((a+a : ℕ) : ℕ∞) ≤ b) :
    Branch (pieceProject p k σ w a t l) := by
  have : IsPerfect p (pt k) := ⟨fun _ => ⟨fun _ _ _ => rfl,fun _ => ⟨(),rfl⟩⟩⟩
  have : Good (uAtlas.std p k σ w l) := ((bu l).base (pb.isPullback _ (latSpace.stdHom p k n E))).source
  have cover := equivariant_piece p k σ r (show uAtlas.Room w l ⊤ from le_top)
  refine cover.prop Branch isoJet.ends_zarSurj (relZariski _) (latSpace.stdHom ..) ?_
  let i : uAtlas.std p k σ w l ⟶ _ := pb.fst ..
  have sq := (pb.isPullback _ i).paste_horiz (root_pb p k σ r)
  have g := sap.branch (i ≫ returnLeg.clutch ..)
    (fun _ x => (clutch_near p k σ w x).1) (fun _ _ x => (clutch_near p k σ w x).2)
    ((add_le_add le_add_self le_rfl).trans be)
    (sap.open_diagonal p k n σ hb be e)
  exact BaseStable.factor Branch (pb.isPullback ..) (by_ooze r.pos r.clutch _ g) sq (𝟙 _) rfl


lemma piece_branch {l : ℕ∞} (r : MarkRange w a t l) :
    Branch (pieceProject p k σ w a t l) := by
  obtain ⟨rt,re⟩ := MarkRange.level_iff.mp r
  have r₀ := MarkRange.level_iff.mpr ⟨rt,le_rfl⟩
  suffices h : Branch (pieceProject p k σ w a t (MarkRange.level a t)) from
    h.base (piece_drop_pb _ _ _ r₀ re)
  let b := (a+a)+(a+a)+1
  let v := MarkRange.level a t + (b+a+a)
  have e : (MarkRange.level a t : ℕ∞) ≤ v := by exact_mod_cast Nat.le_add_right _ _
  have g := high bu (r₀.increase e) (b := b) (by unfold b; positivity)
    (by exact_mod_cast Nat.le_add_left _ _) (by exact_mod_cast Nat.le_add_right _ 1)
  exact TargetLocal.of_surj Branch (relZariski _) (returnLeg.lower_zar _ _ e)
    (BaseStable.factor Branch (piece_drop_pb _ _ _ r₀ e) g (pb.isPullback ..) (𝟙 _) rfl)

end uBranch
end OAI.NumberTheory.Langlands.LatticeModifications
