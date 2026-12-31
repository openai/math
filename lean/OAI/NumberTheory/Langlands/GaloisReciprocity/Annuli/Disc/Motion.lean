module
import OAI.ArithmeticGeometry.Langlands.FF.B.Topology
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Paint.Brush

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc.Wall
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Paint.Reel

/-!
# Motion on the local disc
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands FF Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc

open Spindle

variable (p : ℕ) [Fact p.Prime] [Theory]

open Paint

def grand : Deck where
  lo := 1 / p
  hi := p
  pos := one_div_pos.mpr (zero_lt_one.trans (one_lt_p p))
  le := by simpa using (inv_lt_one_of_one_lt₀ (one_lt_p p)).le.trans (one_lt_p p).le

omit [Theory] in
lemma grand_center : (1:ℝ) ∈ grand p :=
  ⟨by simpa [grand] using (inv_lt_one_of_one_lt₀ (one_lt_p p)).le, (one_lt_p p).le⟩

variable {p} {d : Deck}

omit [Theory] in
lemma to_grand (g : Inside p d) : d ≤ grand p := d.le_of g.1.le g.2.le

omit [Theory] in
lemma inside_reg (g : Inside p d) {s} (hs : s ∈ d.region) :
    (p:ℝ)⁻¹ < s ∧ s < p := by
  rcases g with ⟨l, r⟩
  rw [one_div] at l
  have pp := zero_lt_one.trans (one_lt_p p)
  exact ⟨((inv_lt_inv₀ pp d.pos').mpr r).trans_le hs.1,
    hs.2.trans_lt (by simpa using
      (inv_lt_inv₀ d.pos (inv_pos.mpr pp)).mpr l)⟩

open Studio Store

def tint (j : Stroke p) : Hub p →ₐ[ℚ_[p]] Hub p :=
  B.map p .unit j.sub fun x => (j.iso x).le

lemma norm_tint (j : Stroke p) (x) : ‖tint j x‖ = ‖x‖ := by
  rw [B.norm_unit, B.norm_unit, tint]
  exact B.gauss_map j.iso (by simp) _

lemma focus_brush (h : (1:ℝ) ∈ d) (j : Stroke p) (x) :
    focus p h (brush j x) = tint j (focus p h x) :=
  (B.map_res _).symm

variable (a : ℕ)

def Fed (j : Stroke p) (f : Pad p a →ₐ[ℚ_[p]] Pad p a) : Prop :=
  (∀ x, f (arrive p a x) = arrive p a (tint j x)) ∧ ∀ y, ‖f y‖ ≤ ‖y‖

open Classical in
def stir (j : Stroke p) : Pad p a →ₐ[ℚ_[p]] Pad p a :=
  if e : ∃ f, Fed a j f then e.choose else AlgHom.id _ _

def Live (j : Stroke p) : Prop := Fed a j (stir a j)

lemma Live.lens {a} {j : Stroke p} (g : Live a j) (h : (1:ℝ) ∈ d) (x) :
    stir a j (lens p a h x) = lens p a h (brush j x) := by
  change stir a j (arrive p a (focus p h x)) = arrive p a (focus p h (brush j x))
  rw [g.1, focus_brush]

variable (p) [WittData]

lemma wall_near {r} (hr : 0 < r) : ∀ᶠ j in germ p, ∀ d, d ≤ grand p →
    ‖wall p d - brush j (wall p d)‖ < r := by
  filter_upwards [Metric.tendsto_nhds.mp (brush_tendsto (wall p (grand p))) r hr] with j h

  intro d l
  rw [←pour_wall p l, brush_pour, ←map_sub]
  rw [dist_comm, dist_eq_norm] at h
  exact (norm_pour ..).trans_lt h

lemma live [Theta] [Divisors] : ∀ᶠ j in germ p, Live a j := by
  filter_upwards [wall_near p (pRad_pos p (a + 1))] with j g
  suffices e : ∃ f, Fed a j f by rw [Live, stir, dite_eq_left e]; exact e.choose_spec
  refine extend p a ((arrive p a).comp (tint j))
    (fun _ => (arrive_norm ..).trans_eq (norm_tint ..)) ?_
  let h := grand_center p
  have m : ‖lens p a h (brush j (wall p _))‖ ≤ pRad p (a + 1) := by
    rw [←sub_sub_cancel (wall p _) (brush _ _), map_sub, lens_wall, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (norm_arrive_bar ..).le ?_)
    rw [norm_neg]
    exact (lens_bound ..).trans (g _ le_rfl).le
  simp only [peg, AlgHom.comp_apply, map_smul, norm_smul, pp_norm]
  rw [←focus_wall p h, ←focus_brush]
  refine (mul_le_mul_of_nonneg_left m (pRad_nonneg ..)).trans ?_
  push_cast
  rw [←pRad_add, neg_add_cancel, pRad_zero]

omit [WittData] in
lemma dense_lens (h : (1:ℝ) ∈ d) : DenseRange (lens p a h) := by
  have c : Continuous (arrive p a) := by
    refine (LipschitzWith.of_dist_le_mul (K:=1) ?_).continuous
    intro x y
    simpa [dist_eq_norm, ←map_sub] using arrive_norm p a (x - y)
  exact (dense p a).comp (B.denseRange_res _ (fun g => (d.free g).elim)) c

lemma stir_tendsto [Theta] [Divisors] (x : Pad p a) :
    Tendsto (fun j => stir a j x) (germ p) (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let h := grand_center p
  obtain ⟨y, g⟩ := (dense_lens p a h).exists_dist_lt x he
  filter_upwards [Metric.tendsto_nhds.mp (brush_tendsto y) ε he, live p a] with j hj l
  let z := lens p a h y
  refine (IsUltrametricDist.dist_triangle_max _ z _).trans_lt (max_lt ?_ (by rwa [dist_comm]))
  refine (IsUltrametricDist.dist_triangle_max _ (stir a j z) _).trans_lt (max_lt ?_ ?_)
  · rw [dist_eq_norm, ←map_sub]
    rw [dist_eq_norm] at g
    exact (l.2 _).trans_lt g
  · rw [l.lens, dist_eq_norm, ←map_sub]
    rw [dist_eq_norm] at hj
    exact (lens_bound ..).trans_lt hj

variable {p a} [Theta] [Divisors]

omit [WittData] in
lemma Live.shift {j : Stroke p} (g : Live a j) {y} (e : Contact j y) :
    ‖ev p a (stir a j (pin p a))‖ ≤ pRad p (y - (a + 1)) := by
  rw [pin, g.1, ev_arrive, peg, map_smul, map_smul, norm_smul, pp_norm,
    bar, xiP, map_sub, map_sub, tint, B.map_teich _ (fun g => False.elim g), map_natCast, map_natCast, theta_teich]
  push_cast
  rw [sub_eq_neg_add y, pRad_add]
  apply mul_le_mul_of_nonneg_left _ (pRad_nonneg ..)
  exact e

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc
