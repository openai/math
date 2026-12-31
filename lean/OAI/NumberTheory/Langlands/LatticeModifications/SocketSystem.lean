module

public import OAI.NumberTheory.Langlands.LatticeModifications.WallCable
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action

/-!
# Hasse action on a wire
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [ZeroCast k p]
  {X Y : Space k} {G : GD X} {H : GD Y} {f : Y ⟶ X}
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {D : ℕ}
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

namespace Gauge

variable {R S : Type} [CommRing R] [CommRing S]

/-- Ghost image at a wire. -/
def im (e : E) : Gauge n E (Laurent p R) →* MatUnit n (Ghost p R) :=
  (MatUnit.map (algebraMap _ _)).comp (Pi.evalMonoidHom _ e)

lemma map_im (φ : R →+* S) (e : E) (x : Gauge n E (Laurent p R)) :
    MatUnit.map (Ghost.map φ) (im e x) = im e (map (Laurent.map φ) x) := by
  apply Units.ext
  ext i j : 1
  exact Ghost.map_laurent φ (matrix x e i j)

lemma im_back (x : Gauge n E (Laurent p A)) (e : E) :
    im e (back σ D x) = MatUnit.map (Ghost.map (pfrobPow A p (-(D:ℤ)))) (im (σ e) x) :=
  (map_im _ (σ e) x).symm

end Gauge

namespace Cable
variable {a b c : Socket p G n E}

def Socket.system (a : Socket p G n E) (e : E) : GhostSystem p G n where
  mat g := Gauge.im e (a.wire g)
  map _ _ := by rw [Gauge.map_im, a.map]
  comp _ _ _ := by rw [a.comp, map_mul]

def Pass.send (v : Pass a b) (e : E) (L : (b.system e).Lat) : (a.system e).Lat where
  atPt x := Lat.gauge (Gauge.im e (v.T x)) (L.atPt x)
  map _ _ := by rw [Lat.map_gauge, L.map, Gauge.map_im, v.map]
  act _ := by
    dsimp only [Socket.system]
    rw [← Lat.gauge_mul, ← map_mul, v.act, map_mul, Lat.gauge_mul, ← L.act]
    rfl

lemma Pass.send_comp (v : Pass a b) (w : Pass b c) (e : E) (L) :
    (v.comp w).send e L = v.send e (w.send e L) := by
  apply GhostSystem.Lat.ext
  intro A inst x
  dsimp only [send, comp]
  rw [map_mul, Lat.gauge_mul]

def action (Z : Cable p G n E σ D) (e : E) (h : σ e = e) :
    Hasse.Action (Z.socket.system e) D where
  T x := Gauge.im e (Z.T x)
  map _ _ := by rw [Gauge.map_im, T, Z.pass.map]
  act _ := by
    rw [Socket.system]
    dsimp only
    rw [← map_mul, Z.act, map_mul, Gauge.im_back, h]

end Cable
end OAI.NumberTheory.Langlands.LatticeModifications
