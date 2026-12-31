module

public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireTransverse
import OAI.NumberTheory.Langlands.WireSys.AttainedTest
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.Interchange
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorPP.Spectate
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Topology.Instances.Real.Lemmas

/-! Deamplification supplement, for reading rank-distance buyer qualifications.
-/

public section
namespace OAI.NumberTheory.Langlands.WireSys.Emb
open scoped Ac

variable {C : Ac} [Tensor C] {S T : WireSys C} (f : S.Emb T) {X Y Z : C}

open Sample in
/-- Distance from the level cannot decrease (normalized) after adding any battery. -/
theorem closest_cyl [S.Attained] (x : T.pred X) :
    ∃ z : S.pred X, ∀ {Y} (p : S.pred (X ⊗ₒ Y)),
      dist (f z) x * T.mass Y ≤ dist (f p) (T.ten.cyl Y x) := by
  let b := bare x
  have bare_f (z : S.pred X) : (bare z).map f = bare (f z) := by
    simp [bare, Sample.map]
  obtain ⟨z, hz, -⟩ := exists_greatest_maximizer S.sequential (fun a : S.Sample X => - b.D (a.map f))
    (by exact ⟨0, by rintro _ ⟨a, rfl⟩; exact neg_nonpos.mpr (D_nonneg ..)⟩)
    (fun a c => by
      have j : (a.join c).map f = (a.map f).join (c.map f) := by
        simp [Sample.map, join, TensorPP.cyl12, TensorPP.cyl13]; rfl
      have m : (a.meet c).map f = (a.map f).meet (c.map f) := by
        simp [Sample.map, meet, TensorPP.cyl12, TensorPP.cyl13]; rfl
      rw [j, m]; linarith [D_submod b (a.map f) (c.map f)])
    (fun a y _ ha lim => by
      rw [bare_f, D_bare]
      exact (tendsto_nhds_unique lim
        (((converges_map f a y).mpr ha).tendsto_D b).neg).le)
  refine ⟨z, fun {Y} p => ?_⟩
  by_cases h : 0 < T.mass Y
  · rw [dist_comm (f p), ← le_div_iff₀ h]
    specialize hz ⟨Y, by rw [f.mass_eq]; exact h, p⟩
    rw [bare_f, D_bare] at hz
    unfold b at hz
    rw [bare_err, bare_D] at hz
    exact neg_le_neg_iff.mp hz
  · exact (mul_nonpos_of_nonneg_of_nonpos dist_nonneg (not_lt.mp h)).trans dist_nonneg

private theorem app_amp (W : C) (p : S.pred (X ⊗ₒ Y)) :
    f (S.ten.cyl12 W p) = T.ten.cyl12 W (f p) := by
  unfold TensorPP.cyl12
  rw [f.app_map, f.app_cyl]

private theorem rect_lemma (x : T.pred X) (i : T.pred Y) (W : C) :
    T.ten.cyl12 W (T.ten.rect x i) = T.ten.rect x (T.ten.cyl W i) := by
  unfold TensorPP.cyl12 TensorPP.rect
  rw [T.ten.cyl_inf, T.map_hom_inf, T.ten.cyl_assoc, T.ten.lcyl_cyl_eq]
  rfl

variable [S.Attained] [T.Independent] [T.HasTransverse]

-- Remove pure (not quotient) spectator via transverse projection,
-- as in Sub.Approx.AttainRect.
private theorem closest_rect (x : T.pred X) :
    ∃ z : S.pred X, ∀ {Z} (i : T.pred Z) (p : S.pred (X ⊗ₒ Z)),
      dist (f z) x * rk i ≤ dist (f p) (T.ten.rect x i) := by
  obtain ⟨z, hz⟩ := f.closest_cyl x
  refine ⟨z, ?_⟩
  intro Z i p
  obtain ⟨Y, hY⟩ := T.exists_mass _ (T.rk_nonneg i)
  obtain ⟨W, g, hW, k⟩ := T.transverse Z Y
  have m : T.mass (Y ⊗ₒ W) = rk i := by rw [mass_tensor, hY, hW, mul_one]
  have t : T.map g (T.ten.cyl W i) = ⊤ :=
    eq_of_le_of_rk_ge le_top (by rw [T.rk_top, m, k, hY, min_self])
  have b : T.map (X ◁ₐ g) (T.ten.cyl12 W (T.ten.rect x i)) =
      T.ten.cyl (Y ⊗ₒ W) x := by
    rw [rect_lemma, TensorPP.Interchange.right T.interchange, t, T.ten.rect_top]
  specialize hz (S.map (X ◁ₐ g) (S.ten.cyl12 W p))
  rw [m, ← b] at hz
  apply hz.trans
  rw [f.app_map, app_amp]
  apply (T.dist_map ..).trans
  rw [dist_cyl12, hW, mul_one]

omit [T.HasTransverse] in
private theorem trim_battery (x : T.pred X) {i j k : T.pred Z} (ij : i ≤ j)
    (disj : i ⊓ k = ⊥)
    (mass : rk (j ⊓ k) = rk j - rk i) :
    T.ten.rect x (j ⊓ k) =
      (T.ten.rect x j ⊔ T.ten.lcyl X i) ⊓ T.ten.lcyl X k := by
  apply eq_of_le_of_rk_ge
  · exact le_inf ((T.ten.rect_mono le_rfl inf_le_left).trans le_sup_left)
      (inf_le_right.trans (T.ten.lcyl_mono X inf_le_right))
  · let a := T.ten.lcyl X i
    let u := T.ten.rect x j ⊔ a
    let v := T.ten.lcyl X k
    have hi : T.ten.rect x j ⊓ a = T.ten.rect x i := by
      unfold TensorPP.rect
      rw [inf_assoc, inf_eq_right.mpr (T.ten.lcyl_mono X ij)]
    have va : (u ⊓ v) ⊓ a = ⊥ := by
      have : v ⊓ a = ⊥ := by
        unfold v a
        rw [inf_comm, ← T.ten.lcyl_inf, disj, T.ten.lcyl_bot]
      rw [inf_assoc, this, inf_bot_eq]
    have h := rk_sup_add_rk_inf (T.ten.rect x j) a
    have q := rk_sup_add_rk_inf (u ⊓ v) a
    rw [va, T.rk_bot] at q
    rw [hi, T.rk_rect, T.rk_rect] at h
    rw [T.rk_rect, mass]
    linarith [rk_mono (show (u ⊓ v) ⊔ a ≤ u from sup_le inf_le_left le_sup_right)]

/-- Interval spectators may even be *nonlevel*.
After arbitrary amplification, strength of closeness of the resulting literal cut
to the level (in amplified units) implies at least the same strength on
the original cut — exactly, so no rate loss even comparing huge raw operands. -/
theorem closest_interval (x : T.pred X) :
    ∃ z : S.pred X, ∀ {Z} {i j : T.pred Z}, i ≤ j → ∀ p : S.pred (X ⊗ₒ Z),
      dist (f z) x * (rk j - rk i) ≤
        dist (f p) (T.ten.rect x j ⊔ T.ten.lcyl X i) := by
  obtain ⟨z, hz⟩ := f.closest_rect x
  refine ⟨z, ?_⟩
  intro Z i j ij p
  obtain ⟨Y, hY⟩ := T.exists_mass _ (T.rk_nonneg i)
  obtain ⟨W, g, hW, h⟩ := T.transverse Z Y
  let k := T.pre g ⊥
  let c := T.ten.cyl W (X := Z)
  have hc (v) : rk (c v) = rk v := by rw [show c v = T.ten.cyl W v from rfl, T.rk_cyl, hW, mul_one]
  have hr (v) (iv : i ≤ v) : rk (c v ⊓ k) = rk v - rk i := by
    have hv := h v
    rw [T.rk_map_eq_sub, hc, hY, min_eq_right (rk_mono iv)] at hv
    linarith
  have di : c i ⊓ k = ⊥ :=
    (eq_of_le_of_rk_ge bot_le (by rw [hr i le_rfl, T.rk_bot]; simp)).symm
  have old := hz (c j ⊓ k)
    (S.ten.cyl12 W p ⊓ S.ten.lcyl X (S.pre g ⊥))
  rw [f.app_inf, f.app_lcyl, f.app_pre, f.app_bot, app_amp, hr j ij] at old
  let a := T.ten.rect x j ⊔ T.ten.lcyl X i
  have amp : T.ten.cyl12 W a = T.ten.rect x (c j) ⊔ T.ten.lcyl X (c i) := by
    have add : T.ten.cyl12 W a =
        T.ten.cyl12 W (T.ten.rect x j) ⊔ T.ten.cyl12 W (T.ten.lcyl X i) := by
      unfold a TensorPP.cyl12
      rw [T.ten.cyl_sup, T.map_sup]
    rw [add, rect_lemma, ← T.ten.top_rect i, rect_lemma, T.ten.top_rect]
  rw [trim_battery x (T.ten.cyl_mono W ij) di
    (by rw [hc, hc]; exact hr j ij), ← amp] at old
  apply old.trans
  refine le_trans (le_add_of_nonneg_left dist_nonneg)
    ((dist_sup_add_dist_inf _ (T.ten.lcyl X k) _ (T.ten.lcyl X k)).trans ?_)
  rw [dist_self, add_zero, T.dist_cyl12, hW, mul_one]

end OAI.NumberTheory.Langlands.WireSys.Emb
