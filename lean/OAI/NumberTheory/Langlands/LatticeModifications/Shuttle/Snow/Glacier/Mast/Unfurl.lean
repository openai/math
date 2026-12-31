module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.Glacier.Mast.Wharf
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.Sailcloth
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Route.Shimmy

/-!
# Routing receipt strokes to the album
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

open Supply Filter


open PIT Quilt
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
variable {A : Face} {q : ℤ} {r : Run A q} {n : ℕ}

namespace Glacier
variable (g : Glacier H r)

open Probe _root_.CategoryTheory
variable {d : A → ℕ}

namespace Mast

variable {g}
variable (m : g.Mast v d)

open DG
variable [Db.Law]
variable {L : Raw H v ⥤ SubLine d r.patch ⥤ (vista H.st.U v).Obj}
variable {J : Raw H v ⥤ SubLine d r.patch ⥤ Pole d ⥤ (vista H.st.U v).Obj}

variable (t : Tilt H.st.U H.region)

omit [Db.Law] in
lemma shift {ρ : PIT.Region M} {s : Grain M.N → Prop} (h : s ≤ H.Grown)
    {x y : Yard H.st.U v ρ s} (f : x ⟶ y) :
    ∀ᶠ i in H.st.U.f,
      (quill _ _ _ _).link ((t.shift h).map f) i =
        liftLink t.move ((quill _ _ _ _).link f) i := by
  filter_upwards [t.year_shift h f] with i e
  exact congrArg speck e

omit [Db.Law] in
lemma soloLive (x : g.field v) (z) (h : (g.crop v d).good x z) :
    Snow.soloLive m.p.w m.t.stamp ((t.shift g.good).obj x) z :=
  ⟨h, (Route.curl H.st.U v _ _ _).symm.clear
    ((m.solo (g.good _ x.grown) z (Face.White.nonneg h)).clear m.bright)⟩


def soloBook (s : Single m.p.w m.t.stamp L) :
    Quilt.Solo (quill _ v ⊤ g.wide) m.screen (t.shift g.good ⋙ L) t.move (g.crop v d).good where
  row _ := (s.row _).add
  face x z h := (Route.curl H.st.U v _ _ _).via
    ((s.row ((t.shift g.good).obj x)).face z (m.soloLive t x z h))
  forSlot u e f := by
    apply (Route.curl₁ _ _ _ _ _).via
    apply (s.stitch ((t.shift g.good).map f) _ _ _).agree
    filter_upwards [shift t g.good f] with i h
    simp only [Link.wr,ribbon,Link.wl,h]
    rfl
  forScene u e n :=
    (Route.curl₂ _ _ _ _ _).via ((s.row _).edge _ _ _ _ n)

omit [Db.Law] in
lemma whiten {F : Face} {x y : Qty} (a : F.White x) (b : F.supports y)
    (u : 0 ≤ y) : F.White (x+y) := by
  refine ⟨a.supports.add b,add_nonneg a.nonneg u,fun j h => ?_⟩
  obtain ⟨k,z⟩ := a.positive j h
  exact ⟨k,z.trans_le (le_add_of_nonneg_right (u _))⟩

omit [Db.Law] in
lemma pairLive (x : g.s.yard v) (z y) :
    Snow.pairLive m.p.w m.dawn m.t.stamp ((t.shift g.s.good).obj x) z y := by
  have lo := g.white_seed x.grown _ z.2.1
  refine ⟨?_, (Route.whorl _ _ _ _ _ _).symm.clear
    ((m.joint (g.s.good _ x.grown) y z lo.nonneg).clear m.bright)⟩
  rw [← add_assoc]
  exact whiten lo (support (g:=g) _) (Face.extend_nonneg y.2)

def jointBook (b : Double m.p.w m.dawn m.t.stamp J) :
    Quilt.Pair (quill _ v H.region g.s.inv) m.screen m.dawn
      (t.shift g.s.good ⋙ J) t.move where
  row _ := b.row _
  echo x z := {
    add := b.add _ _
    face y := (Route.whorl _ _ _ _ _ _).via
      (b.face ((t.shift g.s.good).obj x) z y (m.pairLive t x z y))
    edge y y' i := (Route.whorl₂ _ _ _ _ _ _).via
      (b.vert _ z y y' i _ _)
  }
  forSlot f z y := by
    apply (Route.whorl₁ _ _ _ _ _ _).via
    apply (b.stitch ((t.shift g.s.good).map f) z y _ _).agree
    filter_upwards [shift t g.s.good f] with i h
    simp only [Link.wr,ribbon,Link.wl,h]
    rfl
  forScene x z z' i y :=
    (Route.whorl₃ _ _ _ _ _ _).via (b.hori _ z z' i y _ _)

end Mast
end Glacier
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow
