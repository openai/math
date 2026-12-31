module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Louver
public import OAI.NumberTheory.Langlands.AG.GD.Flammable

/-!
# Marker generation at the special stage

Variant of the Warden definitions with only a special stage
(not necessarily the special fiber of a compatible model).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space GD Rain Filter Ordnance

variable {R : Roster} {D : Setting R} {S : Shape R}

structure Film (D : Setting R) (S : Shape R) where
  O : Layer S
  r : Reading D O
  Y : Special O

namespace Film

variable (X : Film D S)

abbrev screen : Screen D S := ⟨X.O, X.r⟩

abbrev baseStage (X : Film D S) : Stage (S.atlasAct X.O.level) :=
  ⟨_,_,_,_,X.Y.equivariant_base⟩

variable (c : Clasp S) (h : (X.O.level : ℕ∞) ≤ c.l)

/-- Special model at marked data, framed. -/
abbrev hearth :=
  (baseStage X).pull (c.stage.equivariant.trans (S.equivariant_forget h))

/-- Pullback projection to special model. -/
abbrev leave : (X.hearth c h).space ⟶ X.Y.space :=
  pb.fst ..

def leaveMap : GD.Map (X.hearth c h).gd X.Y.gd (X.leave c h) :=
  ((baseStage X).pull_equivariant (c.stage.equivariant.trans (S.equivariant_forget h))).map

/-- Projection to screen marked data. -/
def wall : (X.hearth c h).space ⟶ c.markedSpace X.screen h :=
  pb.lift (X.leave c h ≫ X.Y.map) _ (pb.condition ..)

def home (δ : D.Stone) : Set (X.hearth c h).space.Pt :=
  ptMap (X.wall c h) ⁻¹' c.locus X.screen h δ

def key (B : Set R.I) (δ : D.Stone) : Set (X.hearth c h).space.Pt :=
  ptMap (X.wall c h) ⁻¹' c.stratum X.screen h B δ

variable {X c h}
  (t : c.Taut X.screen h)

section
lemma key_subset {B δ} : X.key c h B δ ⊆ X.home c h δ :=
  fun _ mem => c.stratum_subset _ _ _ _ mem

include t

lemma isOpen_home (δ) : IsOpen (X.home c h δ) :=
  (t.isOpen δ).preimage (continuous_ptMap _)

lemma stable_home (δ) :
    (X.hearth c h).gd.Stable (X.home c h δ) := by
  let G := (X.hearth c h).gd
  intro z
  obtain ⟨P,a,rfl⟩ := Prism.of_point z
  suffices go : ∀ b : G.arr P.R, point (G.src.app b) P.star ∈ X.home c h δ →
      point (G.tgt.app b) P.star ∈ X.home c h δ by
    rw [ptMap_point,ptMap_point]
    have d := go (G.inv.app a)
    rw [src_inv,tgt_inv] at d
    exact ⟨go a,d⟩
  rintro ⟨y,b,hb⟩
  rw [home, Set.mem_preimage, Set.mem_preimage, ptMap_point, ptMap_point]
  exact t.stable _ _ _ ⟨_,b,hb⟩ (hb.lower _)
    (X.Y.equivariant.act _ _ _).symm rfl rfl _


end

variable (X c) (e : (X.O.level : ℕ∞) ≤ c.l)

structure OnKey (B : Set R.I) : Prop where
  taut : c.Taut X.screen e
  op (δ) : IsOpen (X.key c e B δ)
  stable (δ) : (X.hearth c e).gd.Stable (X.key c e B δ)

structure Tempered (B : Set R.I)
    : Prop extends X.OnKey c e B where
  firm : c.Firm B
  chart : Charted c.Z
  charted : Charted (X.hearth c e).space
  fresh : (X.hearth c e).gd.Fresh
  piece : B = Set.univ → c.Singleton X.screen e

def Temperate : Prop :=
  ∀ B : Set R.I, ∀ᶠ a in atTop, ∀ᶠ q in Eon.high,
    ∃ (h : q.Valid (S.arrow B) a) (e : (X.O.level : ℕ∞) ≤ q.l), X.Tempered h.brooch e B


def PassesRaw (B : Set R.I) (L : EPicR X.Y.gd) : Prop :=
  ∀ δ y, y ∈ X.key c e B δ →
    (X.hearth c e).gd.Flammable (X.home c e δ) (EPicR.pull (X.leaveMap c e) L) y

variable (s : Set X.Y.space.Pt)

abbrev grate := (X.hearth c e).gd.red (ptMap (X.leave c e) ⁻¹' s)

abbrev pane := ((X.hearth c e).space.red (ptMap (X.leave c e) ⁻¹' s)).ι

abbrev grateMap :=
  Crystal.restrict (X.leaveMap c e) (Set.mapsTo_preimage (ptMap (X.leave c e)) s)

/-- Test at exact basic slots, on the selected union, in every clamped chart
(retaining the partial marking). See `Flammable`. -/
def Passes (B : Set R.I) (L : EPicR (X.Y.gd.red s)) : Prop :=
  ∀ δ y, ptMap (X.pane c e s) y ∈ X.key c e B δ →
    (X.grate c e s).Flammable (ptMap (X.pane c e s) ⁻¹' X.home c e δ)
      (EPicR.pull (X.grateMap c e s) L) y


end Film
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
