module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc.Ruler
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc.Motion
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Node.Window
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Through the window
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands FF Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc

open Tube Spindle Paint Index Node

section Tight

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]

lemma tight_close {x y : R} (hx : Tight x) (g : ‖y - x‖ < 1) : Tight y := by
  intro a
  rcases eq_or_ne a 0 with rfl | n
  · simp
  have e : ‖(y - x) * a‖ < ‖x * a‖ := (norm_mul_le ..).trans_lt (by
    rw [hx]; exact mul_lt_of_lt_one_left (norm_pos_iff.mpr n) g)
  rw [←sub_add_cancel y x, add_mul]

  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm e.ne, max_eq_right e.le, hx]

end Tight

variable (p : ℕ) [Fact p.Prime] [Theory] [WittData] [Theta] [Divisors]
variable (a k : ℕ)

lemma match_pair [Laws] (z : Pad p a) {t : ℝ} (large : 1 ≤ t)
    (h : ‖z - pin p a‖ < 1) (g : ‖ev p a z‖ ≤ pRad p t) :
    ∃ q : Pair p (Pad p a), q.x = pin p a ∧ Associated z q.y ∧ q.t = t := by
  obtain ⟨b, e, nb⟩ := ev_lift p a (ev p a z)
  obtain ⟨u, hu⟩ : pin p a ∣ z - b := by rw [pin_dvd, map_sub, e, sub_self]
  have t0 : pRad p t < 1 := by rw [←pRad_zero p, pRad_lt_pRad]; linarith
  have m : ‖u - 1‖ < 1 := by
    rw [←pin_mul p a, mul_sub, ←hu, mul_one, sub_right_comm, sub_eq_add_neg _ b]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
      (max_lt h (by rw [norm_neg]; exact (nb.trans g).trans_lt t0))
  have tu := tight_close tight_one m
  let v := Units.ofNearby 1 u (by simpa)
  let y := z * v⁻¹.val
  have eu : y * u = z := by change z * v⁻¹.val * v.val = _; rw [mul_assoc, v.inv_mul, mul_one]
  have n : pin p a - y ∈ drum p t := by
    rw [mem_drum, ←tu, mul_comm, sub_mul, ←hu, eu]
    simpa using nb.trans g
  have gy := (pin_gauge p a).near
    (tight_close (pin_mul p a)
      (by rw [norm_sub_rev]; exact (mem_drum.mp n).trans_lt t0))
    (smaller large n)
  exact ⟨⟨_, _, _, large, n, pin_gauge p a, gy⟩, rfl, ⟨v⁻¹, rfl⟩, rfl⟩

def packing (a k : ℕ) : ℝ := 2 + k + k * (a + 2) + k * (a + 2)

omit [Theory] [WittData] [Theta] [Divisors] in
lemma pack_scale :
    (factor p a ^ k * factor p a ^ k) * pRad p (packing a k - 2) = pRad p k := by
  unfold factor
  have e : pRad p (-(a + 2)) ^ k = pRad p (-(a + 2) * k) := by rw [prad_mul, Real.rpow_natCast]
  rw [e, ←pRad_add, ←pRad_add]
  congr 1
  unfold packing; ring

variable [TLaws]

omit [WittData] in
lemma lens_inj {d} (h : (1:ℝ) ∈ d) : Function.Injective (lens p a h) :=
  (arrive_inj ..).comp (B.res_injective _)

lemma window_at {d} (h : (1:ℝ) ∈ d) (Y : Bath p d) (q : Pair p (Pad p a))
    (l : Associated (lens p a h (wall p d)) q.x)
    (r : Associated (lens p a h Y) q.y)
    (s : factor p a * ‖wall p d - Y‖ < 1) :
    ∃ w : Window p (Pad p a) d k (packing a k),
      w.X = wall p d ∧ w.Y = Y ∧ w.pair = q ∧ w.read = reader p a h := by
  have m := (wall_link p h a)
  have both := (m.pow k).mul ((m.near s).pow k)
  have eq : Associated (lens p a h (wall p d ^ k * Y ^ k)) (q.blank k) := by
    rw [map_mul, map_pow, map_pow]
    exact l.pow_pow.mul_mul r.pow_pow
  refine ⟨{
    center := h
    pair := q
    X := wall p d
    Y := Y
    read := reader p a h
    bound := lens_norm p h a
    normX := wall_norm ..
    left := l
    right := r
    regular := ?_
    inverse := ?_
    reflect := both.reflect
    lift := ?_
    cost := by unfold packing; positivity
  }, rfl, rfl, rfl, rfl⟩
  · obtain ⟨c, e⟩ := eq.dvd
    intro x y g
    change _ * x = _ * y at g
    have reg : IsLeftRegular (q.blank k) :=
      ((q.gx.tight.pow k).mul (q.gy.tight.pow k)).reg
    apply lens_inj p a h
    apply reg
    dsimp only
    rw [e, mul_comm _ c, mul_assoc, mul_assoc, ←map_mul, ←map_mul, g]
  · intro e le no
    rw [map_pow, pour_wall]
    exact wall_inverse _ _ no _
  · intro z nz
    obtain ⟨x, nx, b⟩ := both.lift z
    exact ⟨x, nx.trans ((mul_le_mul_of_nonneg_left nz both.nonneg).trans_eq
      (pack_scale ..)), eq.symm.dvd.trans b⟩

/-- The two-point disc windows, uniformly for the annuli within
the adjacent Frobenius nodes, for every motion on a fixed germ.
The second *wall* is literally transported; the second *pin* may
differ by a unit to achieve the desired contact estimate. -/
theorem windows [Laws] :
    ∀ᶠ j in germ p, ∀ (d : Deck) (h : (1:ℝ) ∈ d), d ≤ grand p →
      ∀ y, Contact j y →
      ∃ w : Window p (Pad p a) d k (packing a k),
        w.X = wall p d ∧ w.Y = brush j (wall p d) ∧ w.read = reader p a h ∧
        y + 1 ≤ w.pair.t + (a + 2) := by
  have fac : 0 < factor p a := pRad_pos ..
  filter_upwards [live p a, wall_near p (inv_pos.mpr fac),
    Metric.tendsto_nhds.mp (stir_tendsto p a (pin p a)) _ (pRad_pos p 1)] with j g nw np
  intro d h le y contact
  rw [dist_eq_norm] at np
  have s : factor p a * ‖wall p d - brush j (wall p d)‖ < 1 :=
    (lt_inv_mul_iff₀ fac).mp (by rw [mul_one]; exact nw d le)
  let z := stir a j (pin p a)
  have dec : ‖ev p a z‖ ≤ pRad p (max 1 (y - (a + 1))) := by
    rw [max_def]
    split
    · exact g.shift contact
    · simpa [ev_pin] using (eval_norm p a (z - pin p a)).trans np.le
  obtain ⟨q, l, r, t⟩ := match_pair p a z (le_max_left ..)
    (np.trans_le (by rw [←pRad_zero p, pRad_le_pRad];norm_num)) dec
  have x : Associated (lens p a h (wall p d)) q.x := by rw [l]; exact wall_assoc ..
  have y' : Associated (lens p a h (brush j (wall p d))) q.y := by
    rw [←g.lens]
    exact ((wall_assoc ..).map (stir a j)).trans r
  obtain ⟨w, u, v, e, f⟩ := window_at p a k h _ q x y' s
  refine ⟨w, u, v, f, ?_⟩
  rw [e, t]
  linarith [le_max_right (1:ℝ) (y - (a + 1))]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc
