module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube.Diversity
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube.Score

/-!
# Two-point jet tariff bound
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Matrix
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube

open Pricing Costume Index

variable {p : ℕ} [Fact p.Prime] {R : Type} [NormedCommRing R] [Algebra (AinfC p) R]
variable [Potable p R]
variable {I : Type} [Fintype I] [DecidableEq I]
variable (q : Pair p R) (T : Tariff) (c : I → Shade)

/-- Normal form for the endpoint of a two-point collision.
After an invertible change preserving the cold/generic/hot flag,
it is a product of punch ideals turned by a safe matrix respecting
a suitable palette. -/
def Pattern (B : ℝ) (K : Plane p (I → R)) : Prop :=
  ∃ (U V : Change I R) (w : I → ℕ) (u : I → ℝ),
    Flagged c p B U ∧ Safe V ∧ (∀ i, w i ≤ T.k) ∧ Block u V ∧
    (∀ i, Phase T.sharp (c i) (u i)) ∧
    K = roll U (roll V (Case p (fun i => q.punch T.k (w i))))

variable {q T c} in
lemma Pattern.blank {B K} (h : Pattern q T c B K) : Box p (q.blank T.k) ≤ K := by
  obtain ⟨U, V, w, u, _, _, hw, _, _, rfl⟩ := h
  rw [←roll_mul, ←roll_box (U * V)]
  exact roll_mono (case_mono fun i => q.blank_dvd (hw i))

structure Ready (C d : ℝ) : Prop where
  buffer : 0 ≤ C
  delay : 0 ≤ d
  budget : Fintype.card I * (T.k * slack C d T.k) ≤ T.E
  count : ∑ i, sign (c i) ^ 2 = 2 * T.q

variable {q T c} {L : Temper} {C d x : ℝ} {X Y : Plane p (I → R)}
variable {V : Change I R} {w : I → ℕ} {u : I → ℝ}

lemma roll_flat (h : Safe V) {k a} :
    roll V (cells (fun _ => q.flat k a)) = cells (fun _ => q.flat k a) := by
  apply roll_safe (triv_block _ ()) h (fun _ => filt p (q.blank k) a)
  intro _ x y hx hy
  simpa using filt_mul hx hy

variable [Laws]

lemma long_range
    (h : L.f 2 + C ≤ q.t + (L.f 0 - C))
    (xy : Y ≤ X)
    (hx : Packed (q.blank T.k) C (L.f ∘ c) X)
    (hy : Packed (q.blank T.k) C (fun _ => L.f 2) Y)
    (hv : Safe V) (hw : ∀ i, w i ≤ T.k) :
    toll X Y (Box p (q.x ^ T.k)) ≤
      toll X Y (roll V (Case p (fun i => q.punch T.k (w i)))) := by
  apply toll_near xy
  have up : X ≤ cells (fun _ => q.flat T.k (L.f 0 - C)) :=
    hx.above.trans (cells_mono fun i => filt_less (sub_le_sub (L.low _) le_rfl))
  have low : cells (fun _ => q.flat T.k (L.f 2 + C)) ≤ Y := hy.below
  refine (inf_le_inf up le_rfl).trans (le_trans ?_ (sup_le_sup le_rfl low))
  rw [←roll_flat hv, ←roll_box V, ←roll_flat hv (a:=L.f 2 + C), ←roll_inf, ←roll_sup]
  apply roll_mono
  rw [Box, Case, Case, ←cells_inf, ←cells_sup]
  exact cells_mono fun i => (q.replace (hw i)).trans
    (sup_le_sup le_rfl ((smaller h).trans le_sup_left))

lemma short_range (r : Ready T c C d)
    (hx : Packed (q.blank T.k) C (L.f ∘ c) X)
    (hy : Packed (q.blank T.k) C (fun _ => L.f 2) Y)
    (hv : Safe V) (hw : ∀ i, w i ≤ T.k) (hb : Block u V)
    (hp : ∀ i, Phase T.sharp (c i) (u i))
    (e : x ≤ q.t + d) (g : x ≤ 3 * L.D) :
    toll X Y (Box p (q.x ^ T.k)) ≤
      toll X Y (roll V (Case p (fun i => q.punch T.k (w i)))) +
        ENNReal.ofReal (T.charge L.D x) := by
  let K := roll V (Case p (fun i => q.punch T.k (w i)))
  let A := cells (fun i => q.flat T.k (L.f (c i) + C))
  let B := cells (fun _ : I => q.flat T.k (L.f 2 - C))
  let Z := cells (fun i => q.slant T.k (ridge L T.k q.t (u i)))
  have off : toll Z B K ≤ gap Z A + toll X Y K := toll_triangle Z hx.below hy.above
  have rz : roll V Z = Z :=
    roll_safe hb hv (fun a => q.slant T.k (ridge L T.k q.t a))
      (fun _ _ _ => tube_mul)
  have rb : roll V B = B := roll_flat hv
  unfold K at off

  have fin : gap Z A ≠ ⊤ := by
    rw [gap_cells]
    simp [q.all_gap]
  rw [←ENNReal.add_le_add_iff_left fin, add_comm (gap Z A), ←add_assoc (gap Z A)]
  have init : toll X Y (Box p (q.x ^ T.k)) ≤
      toll (cells (fun i => q.flat T.k (L.f (c i) - C)))
        (cells (fun _ => q.flat T.k (L.f 2 + C))) (Box p (q.x ^ T.k)) :=
    toll_mono hx.above hy.below
  refine (add_le_add init le_rfl).trans (le_trans ?_ (add_le_add off le_rfl))
  have tail := toll_roll V Z B (Case p (fun i => q.punch T.k (w i)))
  rw [rz, rb] at tail
  rw [tail, Box, Case, Case, toll_cells, gap_cells, toll_cells]
  simp only [toll, q.start_gap, q.all_gap, q.tail_gap (hw _)]
  exact pay L T hp q.pos r.buffer r.delay e g r.budget r.count

/-- A single tariff, fixed before the shape and depth are chosen, pays for
the collision at every depth, with exact cutoff in the long range. -/
theorem bound {B : ℝ} {K} (r : Ready T c (C + B) d)
    (xy : Y ≤ X)
    (hx : Packed (q.blank T.k) C (L.f ∘ c) X)
    (hy : Packed (q.blank T.k) C (fun _ => L.f 2) Y)
    (pat : Pattern q T c B K)
    (large : d + 2 * (C + B) ≤ L.D)
    (depth : min x (3 * L.D) ≤ q.t + d) :
    toll X Y (Box p (q.x ^ T.k)) ≤ toll X Y K + ENNReal.ofReal (T.charge L.D x) := by
  obtain ⟨U, V, w, u, hu, hv, hw, hb, hp, rfl⟩ := pat
  rw [←toll_roll U⁻¹, roll_box, ←toll_roll U⁻¹ X Y, roll_inv]
  have xu := hx.rolled hu.inv (fun _ _ e => L.mono e)
  have yu := hy.rolled hu.inv (fun _ _ _ => le_rfl)
  rcases le_total x (3 * L.D) with g | g
  · rw [min_eq_left g] at depth
    exact short_range r xu yu hv hw hb hp depth g
  · rw [min_eq_right g] at depth
    exact (long_range (by linarith [L.span]) (roll_mono xy) xu yu hv hw).trans le_self_add

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube
