module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Diorama
import OAI.NumberTheory.Langlands.Price.Factor.FactorBasic
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart

/-! Oven Stove at a diorama -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open Sweep DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane Probe
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {U : Studio ι} {L : Lab ι} {m : Seal.Mode} {K : Heart} {d : ℕ}
    {σ : Lab.Stencil Unit ι}

variable {A : Ac.{0}} [Tensor A]
    {g : U.Gauge L m K} {e : Performance (hall U L m).C A} {T : ActionA K.C A}

private lemma tinted {B : TriCat.{0}} {Q : Price B} {x y : B} (h : Q.Icc 0 0 x) (i : x ≅ y) :
    Q.Icc 0 0 y :=
  ⟨fun _ ha => Q.high_iso (h.1 ha) i,Q.low_iso h.2 i⟩

lemma Clear.iso {x y p} (h : Clear g x p) (i : x ≅ y) : Clear g y p :=
  tinted h ((g.atEye p).mapIso i)

lemma clear_gen (r : g.Ready) (w p) (l : U.roll.live w p) :
    Clear g (gen U L m w) p :=
  tinted (r.tails.metal.integral.pure_iHeart (g.ink.lift (U.roll.obj w p))) (r.step w p l).symm

namespace Diorama

variable [CanvasLaw] {n : A → ℝ}
    (dior : Diorama g e T n) (P : U.test.Pencil (one d) σ) (c : cues g e T)

def stove : Stove (X := rackDial U L m σ) e T d where
  s := sonar dior.good P
  H := g.Y.H0
  move x := (c _).via (calibrate dior.good P x)

lemma pure (x v) :
    (dior.stove P c).pure x v ↔ Clear g v (rayPacket P x) :=
  ⟨fun h => tinted h ((listening dior.good P x).symm.app v),
    fun h => tinted h ((listening dior.good P x).app v)⟩

lemma valid {b} (v : U.Valid L b) (inside : Interior L σ) :
    (dior.stove P c).Valid n where
  price := truePrice dior.good P v inside
  zeroth := dior.good.tails.zeroth
  exact := dior.exact
  actor a ha z := by
    have h := Price.Factor.mk_shows (f := e.actor a) (dior.revel.factor _ (inside z)) ha
    exact h
  pure x a v h := (pure ..).mpr (dior.clear _ _ _ ((pure ..).mp h))

variable {F G : Enh (hall U L m).C (hall U L m).C}

lemma test {picker slits height β r ξ ε}
    (t : Glowing (F := F) (G := G) c n slits P height picker β r ξ)
    (ready : g.Ready) (full : AT.id _ ∈ slits) (le : ξ ≤ ε/2) (s) :
    (dior.stove P c).Test r n β ε (height s) (U.mullion L m K g.view (picker s) slits) := by
  obtain ⟨y,i,p,l,d,t⟩ := t
  refine ⟨⟨y,i⟩,p,l,d,?_⟩
  rintro x hx v ⟨w,j,h,sill,home⟩
  obtain ⟨live,clear,pierce⟩ := t _ w h _ hx
  obtain ⟨monic,hj⟩ := home _ live g.Y ready.tails
  let b := rayPacket P x
  obtain ⟨a,ha,eqa⟩ : ∃ a ∈ slits, ((g.Γ b).map j).range = (a.app _).range :=
    hj.elim (fun eq => ⟨_,full,eq.trans (Mor.range_aid _).symm⟩) id
  have u := (pierce a ha).weaken le
  rw [← eqa] at u
  obtain ⟨m',pierce'⟩ := u.via j dior.exact monic (calibrate dior.good P x)
  exact ⟨_,j,sill,m',(pure ..).mpr (clear_gen ready _ _ live),(pure ..).mpr clear,pierce'⟩

end Diorama

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
