module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Sticker
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CollarSurvey

/-!
# Marking a moving collar

A marker bills only the fitted pairs at the peak model. For margin,
the pre-loss reading on each pair should be in the closed interval
`[j*radius, j*finish - 1]`. Then the bill is nonnegative, and in
chord comparisons there's slack to spare.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dome

open Campaign
open Set Filter Topology Sampling Scene Duo AG

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {f : Fan S} {T : Trait S} {N : Precision S} {D : Setting R}
  (P : Dome D f) (e : Season f F)

open Classical in
def marker (j : ℝ) (d : P.Fees) : Sticker D.plaques e.Pair :=
  fun a x => if x ∈ e.here then P.fare e a j d x else 0

structure Margin (j : ℝ) (d : P.Fees) : Prop where
  pos : 0 < j
  range (a : D.Stone) : ∀ x ∈ e.here,
    P.survey e a x d ∈ Icc (j * e.radius) (j * e.finish - 1)

lemma marker_here (a : D.Stone) (j : ℝ) (d : P.Fees) {x} (hx : x ∈ e.here) :
    P.marker e j d a x = P.fare e a j d x := ite_eq_left hx

lemma marker_away (a : D.Stone) (j : ℝ) (d : P.Fees) {x} (hx : x ∉ e.here) :
    P.marker e j d a x = 0 := ite_eq_right hx

variable {P e} {j : ℝ} {d : P.Fees}

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Season.short_bounds (he : 0 ≤ e.radius) {x : e.Pair}
    (hx : x ∈ e.here) : e.shortfall x ∈ Icc 0 e.radius :=
  (Season.Fits.inband hx he).bounds

lemma Margin.bounds (m : P.Margin e j d) (he : e.Active T N) (a : D.Stone) (x) :
    P.marker e j d a x ∈ Icc 0 (j * e.finish) := by
  by_cases hx : x ∈ e.here
  · rw [P.marker_here _ _ _ _ hx, fare]
    obtain ⟨l,u⟩ := m.range a x hx
    obtain ⟨p,q⟩ := Season.short_bounds he.radius_pos.le hx
    exact ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_left q m.pos.le).trans l),
      le_trans (sub_le_self _ (mul_nonneg m.pos.le p)) (by linarith only [u])⟩
  rw [P.marker_away _ _ _ _ hx]
  exact ⟨le_rfl, (mul_pos m.pos he.finish_pos).le⟩

namespace Stationary

variable (s : P.Stationary e)
include s

lemma locally (j : ℝ) (d : P.Fees) (a : D.Stone) (x) :
    ∀ᶠ b in 𝓝 a, ∀ c > 0, ∀ y ∈ e.C.duo.ball x c,
      P.marker e j d b y = P.marker e j d a y := by
  filter_upwards [s.stone a (mate x false)] with b hb c hc y hy
  by_cases h : y ∈ e.here
  · rw [P.marker_here _ _ _ _ h, P.marker_here _ _ _ _ h, fare, fare,
      hb y h ⟨c,hc,duo_ball.mp hy false⟩]
  rw [P.marker_away _ _ _ _ h, P.marker_away _ _ _ _ h]

lemma lc (j : ℝ) (d : P.Fees) (x) :
    IsLocallyConstant fun a => P.marker e j d a x := by
  rw [IsLocallyConstant.iff_eventually_eq]
  exact fun a => (s.locally j d a x).mono fun b h => h 1 one_pos x (e.C.duo.mem_ball x 1)

lemma pattern (j : ℝ) (d : P.Fees) : (P.marker e j d).Patterned e.C.duo.ball := by
  intro a x c hc ε hε
  filter_upwards [s.locally j d a x] with b hb y hy
  rw [hb c hc y hy, sub_self, abs_zero]
  exact hε.le

lemma level : ∃ r, ∀ j d, ∀ u ≥ r, (P.marker e j d).Plateau e.C.duo.ball u := by
  obtain ⟨r,h⟩ := s.plateau
  refine ⟨r, fun j d u hu a x y hy => ?_⟩
  have hy' := e.C.duo.antitone_ball x hu hy
  by_cases hx : x ∈ e.here
  · obtain ⟨hy,l,k⟩ := h hx y hy'
    rw [P.marker_here _ _ _ _ hx, P.marker_here _ _ _ _ hy, fare, fare, l, k]
  have hn : y ∉ e.here := fun b => hx (h b x (Near.symm hy')).1
  rw [P.marker_away _ _ _ _ hx, P.marker_away _ _ _ _ hn]

lemma natural (j : ℝ) (d : P.Fees) : (P.marker e j d).Natural := by
  intro a g x
  have link (t) :
      f.Link e.C t (mate (g • x) false) (mate (g • x) true) ↔
        f.Link e.C t (mate x false) (mate x true) := by
    rw [mate_smul, mate_smul]
    unfold Fan.Link
    exact ⟨fun h => by simpa only [inv_smul_smul] using h.smul g⁻¹, fun h => h.smul g⟩
  have mem : g • x ∈ e.here ↔ x ∈ e.here := link e.start
  have sh : e.shortfall (g • x) = e.shortfall x := by
    simp only [Season.shortfall, Season.loss, Season.inband, link]
  by_cases hx : x ∈ e.here
  · rw [P.marker_here _ _ _ _ hx, P.marker_here _ _ _ _ (mem.mpr hx), fare, fare,
      sh, s.covariant a x hx]
  rw [P.marker_away _ _ _ _ hx, P.marker_away _ _ _ _ (mem.not.mpr hx)]

lemma regular (he : e.Active T N) :
    ∃ r, ∀ j d, P.Margin e j d → (P.marker e j d).Regular e.C.duo.ball r := by
  obtain ⟨r,h⟩ := s.level
  exact ⟨r, fun j d m => {
    bounded := ⟨_, fun a x => by
      rw [abs_of_nonneg (m.bounds he a x).1]
      exact (m.bounds he a x).2⟩
    natural := s.natural j d
    printed := fun x => (s.lc j d x).continuous
    plateau := h j d
    patterned := s.pattern j d }⟩

end Stationary
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dome
