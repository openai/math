module

public import OAI.NumberTheory.Langlands.LatticeModifications.SocketSystem
public import OAI.NumberTheory.Langlands.LatticeModifications.LatCoset

/-!
# Standard lattice on a socket
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [ZeroCast k p]
  {X Y : Space k} {G : GD X} {H : GD Y} {f : Y ⟶ X}
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {D : ℕ}
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

lemma Gauge.im_laurent {R : Type} [CommRing R] (e : E) (g : Gauge n E (WittVector p R)) :
    im e (laurent g) = MatUnit.map (algebraMap _ _) (g e) := by
  rw [IsScalarTower.algebraMap_eq (WittVector p R) (Laurent p R) (Ghost p R)]
  rfl

lemma Gauge.Bounded.gauge_im {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
    {g : Gauge n E (Laurent p R)} (h : g.Bounded 0) (e : E) :
    Lat.gauge (im e g) (Lat.std p n R) = Lat.std p n R := by
  obtain ⟨g,rfl⟩ := bounded_zero_iff.mp h
  rw [im_laurent, ← Lat.ofFrame_eq, ← Lat.ofFrame_one]
  exact ((Lat.ofFrame_eq_iff ..).mpr ⟨g e,one_mul _⟩).symm

namespace Cable

def Socket.std (a : Socket p G n E) (e : E) : (a.system e).Lat where
  atPt _ := Lat.std p n _
  map _ _ := Lat.map_std _
  act g := (a.integral g).gauge_im e

namespace Pass

variable {a b : Socket p G n E} (u : Pass a b)

/-- Transported lattice from the other socket. -/
def rel (e : E) : (a.system e).Lat :=
  u.send e (b.std e)

lemma rel_at (e : E) (x : X A) :
    (u.rel e).atPt x = Lat.ofFrame (Gauge.im e (u.T x)) :=
  (Lat.ofFrame_eq _).symm

lemma rel_eq (h : u.Narrow 0) (e : E) : u.rel e = a.std e := by
  refine GhostSystem.Lat.ext ?_
  intro A inst x
  have g : (u.T x).Bounded 0 := by simpa only [Nat.cast_zero] using h x
  exact g.gauge_im _

lemma rel_pull (w : GD.Map H G f) (e : E) :
    (u.pull w).rel e = (u.rel e).pull w := rfl

end Pass

variable (z : Cable p G n E σ D)

abbrev std (e : E) := z.socket.std e

lemma back_std (e : E) (he : σ e = e) :
    (z.action e he).back (z.std e) = z.pass.rel e := by
  refine GhostSystem.Lat.ext ?_
  intro A inst x
  change Lat.gauge _ ((Lat.std ..).map _) = _
  rw [Lat.map_std]
  rfl

end Cable
end OAI.NumberTheory.Langlands.LatticeModifications
