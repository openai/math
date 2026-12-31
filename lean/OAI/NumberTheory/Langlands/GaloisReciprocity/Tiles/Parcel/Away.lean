module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Spin
public import OAI.NumberTheory.Langlands.PortPiece
import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.PortSide

/-!
# Controlled ports and flags away from a port

Away supports are closed under flag operations by factoring all
ports through one chosen complement. A shifted increment on a
fresh port, paired against a state away from it, reduces to a test
on this complement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Port


variable {A B D E F : Alphabet}

/-- Port b shifted, with control on a. -/
def mounted {a : Port A D} {b : Port B D} (h : a.Apart b) (s : Shift A B) :
    Port B D :=
  (spin s).trans h.pair

section

variable {a : Port A D} {b : Port B D} (h : a.Apart b) (s : Shift A B)

@[simp] lemma mounted_get (z : D) :
    (mounted h s).get z = s (a.get z) (b.get z) := rfl

lemma mounted_put (z : D) (v : B) :
    (mounted h s).put z v = b.put z ((s (a.get z)).symm v) := by
  simp only [mounted, put_trans, Apart.put_pair, spin_put, Apart.get_pair]
  rw [h, put_get]

lemma mounted_apart {c : Port E D} (ha : a.Apart c) (hb : b.Apart c) :
    (mounted h s).Apart c := by
  intro z v w; rw [mounted_put,mounted_put,ha.get,hb]

lemma mounted_orbit (z w : D) :
    (mounted h s).Orbit z w ↔ b.Orbit z w := by
  rw [orbit_iff_exists,orbit_iff_exists]
  simp only [mounted_put]
  symm
  exact (s (a.get z)).symm.surjective.exists

end

abbrev rear (p : Port A D) : Port p.piece.rest D := p.piece.compl.port

lemma rear_apart (p : Port A D) : (rear p).Apart p := by
  have h := p.piece.apart.symm; rw [piece_port] at h; exact h

lemma orbit_rear (p : Port A D) (x y) :
    (rear p).Orbit x y ↔ p.get x = p.get y := by
  rw [rear, EN.Piece.compl_port_orbit, piece_apply, piece_apply]

lemma get_rear (p : Port A D) (x y) :
    (rear p).get x = (rear p).get y ↔ p.Orbit x y := by
  rw [orbit_iff_compl]; rfl

lemma rear_exhausts {a : Port A D} {p : Port E D} (h : a.Apart p) :
    ∃ r, trans r (rear p) = a := by
  apply factor_put
  intro x y b i
  have e : (rear p).get (a.put ((rear p).put x b) i) =
      (rear p).get (a.put ((rear p).put y b) i) := by
    have o : p.Orbit ((rear p).put x b) ((rear p).put y b) := by
      rw [← get_rear,get_put,get_put]
    obtain ⟨_,e⟩ := ((orbit_iff_exists _).mp o)
    rw [← e,h,(rear_apart p).get]
  rw [← e, eq_comm]
  exact (orbit_rear p x (a.put ((rear p).put x b) i)).mpr (by
    rw [h.symm.get,(rear_apart p).symm.get])

def descend {a : Port A D} {p : Port E D} (h : a.Apart p) :
    Port A p.piece.rest := (rear_exhausts h).choose

@[simp] lemma descend_rear {a : Port A D} {p : Port E D} (h : a.Apart p) :
    (descend h).trans (rear p) = a := (rear_exhausts h).choose_spec

lemma apart_pair {a : Port A D} {b : Port B D} {c : Port E D}
    (g : a.Apart b) (ha : c.Apart a) (hb : c.Apart b) : c.Apart g.pair := by
  intro x y z
  rw [g.put_pair,g.put_pair,ha,hb]

variable {R : Rack}

/-- Lives away from a port. -/
def Away (p : Port E D) (x : R.Flag D) : Prop :=
  ∃ y, R.run (rear p) y = x

lemma away {a : Port A D} {p : Port E D} (h : a.Apart p) (x : R.Flag A) :
    Away p (R.run a x) :=
  ⟨R.run (descend h) x, by rw [← Rack.run_trans,descend_rear]⟩

variable {p : Port E D} {x y : R.Flag D}

lemma Away.add (h : Away p x) (g : Away p y) : Away p (x+y) := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := g
  exact ⟨_,Rack.run_add ..⟩

lemma Away.scale (h : Away p x) (c : ℝ) : Away p (x.scale c) := by
  obtain ⟨_,rfl⟩ := h
  exact ⟨_,Rack.run_scale ..⟩

lemma test_ambient {a : Port A D} {b : Port B D}
    (ab : a.Apart b) (pa : a.Apart p) (bp : (rear p).Apart b)
    (s : Shift A B) (x : R.Flag B) (y : R.Flag p.piece.rest) :
    test y (fun v => s ((descend pa).get v)) x =
      pairing (R.run (mounted ab s) x) (R.run (rear p) y) := by
  have e : mounted bp (fun v => s ((descend pa).get v)) = mounted ab s := by
    refine Port.ext (fun z i => ?_)
    rw [mounted_put, mounted_put, ← get_trans, descend_rear]
  rw [test_embed _ _ _ bp.pair,bp.left_pair,← mounted,e]

lemma rear_pair {a : Port A D} {b : Port B D} (ab : a.Apart b) :
    (rear ab.pair).Apart a ∧ (rear ab.pair).Apart b := by
  constructor
  · have h := (rear_apart ab.pair).pre_right (.left A B)
    rwa [ab.left_pair] at h
  · have h := (rear_apart ab.pair).pre_right (.right A B)
    rwa [ab.right_pair] at h

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
