module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Artist

/-!
# Lacing S
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley
open _root_.CategoryTheory Filter DG Emission Cuisine Supply PIT Freight
open scoped Ac
open Stand

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {F : Face} {m : S.Records}
variable {I' : Type} {S' : Theme I'} {x' : Years K S'} {U' : UFrame I'}
  {F' : Face} {m' : S'.Records}
variable {G : Face} {h : Perch x U F G m} {G' : Face} {h' : Perch x' U' F' G' m'}
variable {M : Type}
variable [GeneralizedBooleanAlgebra M] {t : Trolley h M} {t' : Trolley h' M}
variable {Z : DGCat.{0}} {X : h.X ⟶ h'.X}
open Bandstand Drape

attribute [local irreducible] DGCat.instCategoryObj

variable {L : h.Y ⟶ Z} {R : h'.Y ⟶ Z} {D : Duet L R}
variable (a : t.ArtistS D.A) (b : t'.ArtistS D.D)

lemma ArtistS.tie (eq : t.Ω = t'.Ω)
    {v : h.seed} {w : h'.seed} {p : h.tX.Packet} {q : h'.tX.Packet}
    (l : t.HotX v p) (r : t'.HotX w q)
    (z : Tube.Pulse D.g (t.pierY D.a v p) (t'.pierY D.b w q)) :
    Nonempty (Tie ((t.rawS v p).map L.h) ((t'.rawS w q).map R.h) z
      (a.line l) (b.line r)) := by
  refine Tour.tie D.A D.D D.bridge (a.played _).pays ?_ z
  rw [eq]
  exact (b.played r).pays


variable {d : Unit → ℕ} {σ} {p : h.tX.Pencil d σ} {σ'} {q : h'.tX.Pencil d σ'}
variable {k : Perch.Core X}
variable (c : t.DoseS t' D.g k p q)

private def testWire (t : Trolley h M) (L : h.Y ⟶ Z) (v : h.net.Obj) :
    h.tX.Packet ⥤ Z.Obj :=
  h.tX.gen ⋙ (t.hull.S.src.ob (h.rawGen.obj v)).h ⋙ L.h

omit [Serre.Available] in
private lemma clear_peg {x y u v : Z.Obj} (i : x ≅ u) (j : y ≅ v)
    {f : x ⟶ y} {g n : u ⟶ v} {pg : u ⟶ u}
    (r : IsIso pg ∧ pg ≫ i.inv ≫ f ≫ j.hom = n)
    (h : pg ≫ g = n) :
    f ≫ j.hom = i.hom ≫ g := by
  have := r.1
  have e : i.inv ≫ f ≫ j.hom = g := (cancel_epi pg).1 (r.2.trans h.symm)
  rw [← e, Iso.hom_inv_id_assoc]

private lemma hitch {i j : Probe.Line ℚ d} (f : i ⟶ j)
    {v} {ui : c.ok v i} {uj : c.ok v j}
    (l : Tie (((t.SPlane p).post L.h).row (k.map.obj v) i)
      (((t'.SPlane q).post R.h).row (k.bend.obj v) i) (c.pulse _ _ ui)
      (a.line (c.hot _ _ ui)) (b.line (c.hot' _ _ ui)))
    (r : Tie (((t.SPlane p).post L.h).row (k.map.obj v) j)
      (((t'.SPlane q).post R.h).row (k.bend.obj v) j) (c.pulse _ _ uj)
      (a.line (c.hot _ _ uj)) (b.line (c.hot' _ _ uj))) :
    (testWire t L (k.map.obj v)).map (p.f.map f) ≫ r.iso.hom =
      l.iso.hom ≫ (testWire t' R (k.bend.obj v)).map (q.f.map f) := by
  obtain ⟨u,g,w,hu,hw,m⟩ := c.horiz v f ui uj
  rw [← hu]
  let F := testWire t' R (k.bend.obj v)
  have h : F.map g.arrow ≫ F.map (q.f.map f) = F.map w.arrow := by
    rw [← F.map_comp,hw]
  exact clear_peg _ _ (l.recover r m (a.heel _ _ u) (b.heel _ _ g) (b.heel _ _ w)) h

include a b c in
lemma DoseS.lace (eq : t.Ω = t'.Ω) :
    Nonempty (Lace k.bend (((t.SPlane p).post L.h).pre k.map)
      ((t'.SPlane q).post R.h) (lineHigh d)) := by
  let l v i (h : c.ok v i) := Classical.choice (ArtistS.tie (D := D) a b eq
      (c.hot _ _ h) (c.hot' _ _ h) (c.pulse _ _ h))
  refine ⟨{
    ok := c.ok, high := c.high
    iso := fun v i h => (l v i h).iso
    visa := fun v i h => (l v i h).visa
    thread := fun v {_ _} f h k =>
      hitch (D := D) a b c f (v := v) (ui := h) (uj := k) (l _ _ h) (l _ _ k)
    wire := ?_ }⟩
  intro v w e
  filter_upwards [c.wire e] with i s
  intro hv hw
  exact ((l v i hv).recover (l w i hw) (s hv hw)
      (a.spur _ _ (k.map.map e)) (b.spur _ _ (k.bend.peg e))
      (b.spur _ _ (k.bend.num e))).2

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley
