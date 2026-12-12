module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Triangular
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Profile
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import OAI.NumberTheory.Transcendence.Shared.Matrix.ShiftMore
import OAI.NumberTheory.Transcendence.Shared.MatOp

/-!
# Profiles of fixed frames and arcs

Fix the dormant frame and use its degrees as weights. The active frame is either fixed or
evaluated along an arc. Strict integral maps in the active coordinates induce strict maps of
profiles when they preserve degree in the dormant coordinates. For the arc estimates the
parameters approach zero with radii bounded below by `exp (-S)`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.Variation

open Filter Topology MovingFlags Matrix
open scoped Matrix.Norms.Operator

variable {ι I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {u : Ultrafilter ι} {K S : LogScale u}

/-- LimitEmbedding an active flag with fixed weight/dormant frame. -/
def ofFrames (u : Ultrafilter ι) (G : Frame I ℂ) (F : Frame I (UltraGerm u ℂ)) : Profile u I :=
  ⟨G.degree, F, G.map (constGerm u)⟩

def still (u : Ultrafilter ι) (G F : Frame I ℂ) : Profile u I :=
  ofFrames u G (F.map (constGerm u))

def alongArc (u : Ultrafilter ι) (G : Frame I ℂ) (A : Arc I) (z : ι → ℂ) : Profile u I :=
  ofFrames u G (trail u A z)

lemma alongArc_const (G : Frame I ℂ) (A : Arc I) (z : ℂ) :
    alongArc u G A (fun _ => z) = still u G (A.atPt z) := rfl

variable {G : Frame I ℂ} {H : Frame J ℂ}
variable {M : Matrix J I ℤ}

section

variable {F : Frame I (UltraGerm u ℂ)} {F' : Frame J (UltraGerm u ℂ)}

lemma tame_ofFrames {N} (hg : G.SplitsWeights) (hG : ∀ i, G.degree i ≤ N) (hF : ∀ i, F.degree i ≤ N)
    (hm : S.All .mild F.mat) (hc : S.All .mild F.coor) :
    (ofFrames u G F).Tame K S N where
  wt_le := hG
  act_le := hF
  dorm_le := hG
  act_mat := hm
  act_coor := hc
  dorm_mat := LogScale.All.constGerm G.mat
  dorm_coor := LogScale.All.constGerm G.coor
  dorm_gate := hg.map _

private lemma dormant_arrow {Q : Matrix J I ℂ} (hq : G.Central H Q) :
    (G.map (constGerm u)).Arrow (H.map (constGerm u)) (Q.map (constGerm u)) := by
  unfold Frame.Arrow
  rw [← Frame.map_twist]
  exact hq.toArrow.map _

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private lemma constGerm_glow (u : Ultrafilter ι) (M : Matrix J I ℤ) :
    (M.map (constGerm u)).map (glow u) = (M.map Int.cast).map (constGerm u) :=
  Matrix.ext fun i j => germMap_constGerm u _ (M i j)

private lemma arrow (hg : G.SplitsWeights) (hh : H.SplitsWeights)
    (hd : G.Central H (M.map Int.cast))
    (ha : F.Arrow F' ((M.map Int.cast).map (constGerm u))) :
    (ofFrames u G F).Arrow K S (ofFrames u H F') (M.map (constGerm u)) := by
  have hw : PreservesWeights G.degree H.degree M := by
    intro i j hij
    exact_mod_cast (show (M i j : ℂ) = 0 from hd.toWeight hg hh hij)
  refine Profile.Arrow.strict (LogScale.All.constGerm _) (hw.map _) ?_ ?_
  · rw [constGerm_glow]
    exact ha
  · rw [constGerm_glow]
    exact dormant_arrow hd

end

omit [DecidableEq I] [DecidableEq J] in
lemma ramp_matrixGerm {r : LogScale u} {q : Regime} {B : ι → Matrix I J ℂ}
    (h : r.Good q (seqGerm u B)) : r.All q (matrixGerm u B) :=
  fun i j => h.map (fun m => m i j) (fun m => m.entry_le_opNorm i j)

omit [DecidableEq I] [DecidableEq J] in
lemma sub_matrixGerm_of_tendsto {r : LogScale u} {B : ι → Matrix I J ℂ} {B₀}
    (h : Tendsto B u (𝓝 B₀)) : r.All .sub (matrixGerm u B) := by
  obtain ⟨c, hc⟩ := h.norm.isBoundedUnder_le
  exact ramp_matrixGerm (r.sub_of_bounded c hc)

lemma tame_still {F : Frame I ℂ} {N} (hg : G.SplitsWeights)
    (hG : ∀ i, G.degree i ≤ N) (hF : ∀ i, F.degree i ≤ N) :
    (still u G F).Tame K S N :=
  tame_ofFrames hg hG hF
    (LogScale.All.constGerm F.mat).toMild (LogScale.All.constGerm F.coor).toMild

lemma tame_alongArc {A : Arc I} {N} {z : ι → ℂ} (hg : G.SplitsWeights) (h : A.Hol)
    (hG : ∀ i, G.degree i ≤ N) (hA : ∀ i, A.degree i ≤ N)
    (hz : Tendsto z u (𝓝 0)) : (alongArc u G A z).Tame K S N :=
  tame_ofFrames hg hG hA
    (sub_matrixGerm_of_tendsto (h.continuousAt.tendsto.comp hz)).toMild
    (sub_matrixGerm_of_tendsto (h.coor.continuousAt.tendsto.comp hz)).toMild

private lemma pick_local {B : Type*} [Nonempty B] {p : ι → B → Prop}
    (h : ∀ᶠ i in u, ∃ b, p i b) : ∃ f : ι → B, ∀ᶠ i in u, p i (f i) :=
  ⟨fun i => Classical.epsilon (p i), h.mono fun _ => Classical.epsilon_spec⟩

/-- An assertion `R` on a lift of an arrow which transfers by sampling
on a sequence at the ultrafilter. The assertion will be either the
right-inverse or left-inverse equation. -/
private lemma sections
    (d : I → ℕ) (f : ι → GL I ℂ) (e : J → ℕ) (g : ι → GL J ℂ)
    (R : Matrix I J ℂ → Prop) (R' : Matrix I J (UltraGerm u ℂ) → Prop)
    (r_matrixGerm : ∀ P : ι → Matrix I J ℂ, (∀ᶠ i in u, R (P i)) → R' (matrixGerm u P))
    (r_center : ∀ P, R P → ∃ P', H.Central G P' ∧ R P')
    (hg : G.SplitsWeights) (hh : H.SplitsWeights) (hd : G.Central H (M.map Int.cast))
    {C : ℝ} (hC : 0 < C)
    (ha : ∀ᶠ i in u, Frame.Arrow ⟨d, f i⟩ ⟨e, g i⟩ (M.map Int.cast) ∧
      ∃ P, Frame.Arrow ⟨e, g i⟩ ⟨d, f i⟩ P ∧ R P ∧
        ‖P‖ ≤ Real.exp (C * S.height i)) :
    let X := ofFrames u G (sampleFrame u d f)
    let Y := ofFrames u H (sampleFrame u e g)
    X.Arrow K S Y (M.map (constGerm u)) ∧
      (∃ P, R' P ∧ S.All .mild P ∧ Y.act.Arrow X.act P) ∧
      (∃ P, R' P ∧ K.log.All .sub P ∧ PreservesWeights Y.wt X.wt P ∧ Y.dorm.Arrow X.dorm P) := by
  refine ⟨arrow hg hh hd ?_, ?_, ?_⟩
  · exact arrow_sampleFrame d f e g (fun _ => M.map Int.cast) (ha.mono fun _ h => h.1)
  · obtain ⟨P, hP⟩ := pick_local (ha.mono fun _ h => h.2)
    exact ⟨matrixGerm u P, r_matrixGerm _ (hP.mono fun _ h => h.2.1),
      ramp_matrixGerm ((S.mild_seqGerm _).mpr ⟨C, hC, hP.mono fun _ h => h.2.2⟩),
      arrow_sampleFrame _ _ _ _ _ (hP.mono fun _ h => h.1)⟩
  · obtain ⟨_, _, P₀, _, hP₀, _⟩ := ha.exists
    obtain ⟨P, hc, hP⟩ := r_center _ hP₀
    exact ⟨P.map (constGerm u), r_matrixGerm (fun _ => P) (.of_forall fun _ => hP),
      LogScale.All.constGerm _, (hc.toWeight hh hg).map _, dormant_arrow hc⟩

private lemma sample_surj
    (d : I → ℕ) (f : ι → GL I ℂ) (e : J → ℕ) (g : ι → GL J ℂ)
    (hg : G.SplitsWeights) (hh : H.SplitsWeights) (hd : G.Central H (M.map Int.cast))
    {C : ℝ} (hC : 0 < C)
    (ha : ∀ᶠ i in u, Frame.Arrow ⟨d, f i⟩ ⟨e, g i⟩ (M.map Int.cast) ∧
      ∃ P, Frame.Arrow ⟨e, g i⟩ ⟨d, f i⟩ P ∧ M.map (Int.cast (R := ℂ)) * P = 1 ∧
        ‖P‖ ≤ Real.exp (C * S.height i)) :
    (ofFrames u G (sampleFrame u d f)).Surj K S
      (ofFrames u H (sampleFrame u e g)) (M.map (constGerm u)) := by
  obtain ⟨h₁, h₂, h₃⟩ := sections (K := K) d f e g
    (fun P => M.map (Int.cast (R := ℂ)) * P = 1)
    (fun P => (M.map (constGerm u)).map (glow u) * P = 1)
    (fun P hP => by
      rw [constGerm_glow, ← matrixGerm_const, ← matrixGerm_mul, ← matrixGerm_one]
      exact matrixGerm_congr hP)
    (fun _ hp => hd.exists_right hp) hg hh hd hC ha
  exact ⟨h₁, h₂, h₃⟩

private lemma sample_inj
    (d : I → ℕ) (f : ι → GL I ℂ) (e : J → ℕ) (g : ι → GL J ℂ)
    (hg : G.SplitsWeights) (hh : H.SplitsWeights) (hd : G.Central H (M.map Int.cast))
    {C : ℝ} (hC : 0 < C)
    (ha : ∀ᶠ i in u, Frame.Arrow ⟨d, f i⟩ ⟨e, g i⟩ (M.map Int.cast) ∧
      ∃ P, Frame.Arrow ⟨e, g i⟩ ⟨d, f i⟩ P ∧ P * M.map (Int.cast (R := ℂ)) = 1 ∧
        ‖P‖ ≤ Real.exp (C * S.height i)) :
    (ofFrames u G (sampleFrame u d f)).Inj K S
      (ofFrames u H (sampleFrame u e g)) (M.map (constGerm u)) := by
  obtain ⟨h₁, h₂, h₃⟩ := sections (K := K) d f e g
    (fun P => P * M.map (Int.cast (R := ℂ)) = 1)
    (fun P => P * (M.map (constGerm u)).map (glow u) = 1)
    (fun P hP => by
      rw [constGerm_glow, ← matrixGerm_const, ← matrixGerm_mul, ← matrixGerm_one]
      exact matrixGerm_congr hP)
    (fun _ hp => hd.exists_left hp) hg hh hd hC ha
  exact ⟨h₁, h₂, h₃⟩

lemma surj_still {F : Frame I ℂ} {F' : Frame J ℂ}
    (hg : G.SplitsWeights) (hh : H.SplitsWeights) (hd : G.Central H (M.map Int.cast))
    (ha : F.Surj F' (M.map Int.cast)) :
    (still u G F).Surj K S (still u H F') (M.map (constGerm u)) := by
  obtain ⟨ha, P, hP, hR⟩ := ha
  refine sample_surj F.degree (fun _ => F.basis) F'.degree (fun _ => F'.basis)
    hg hh hd (C := 1) one_pos ?_
  filter_upwards [(S.grows_exp one_pos).eventually_ge_atTop ‖P‖] with i hi
  exact ⟨ha, P, hP, hR, hi⟩

/-- A usable punctured-disk trajectory. -/
structure Punct (S : LogScale u) (z : ι → ℂ) : Prop where
  tends : Tendsto z u (𝓝 0)
  radius : ∀ᶠ i in u, Real.exp (-S.height i) ≤ ‖z i‖

variable {z : ι → ℂ} {A : Arc I} {B : Arc J}

lemma Punct.through (hz : Punct S z) : Tendsto z u (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨hz.tends, ?_⟩
  exact hz.radius.mono fun _ h => norm_pos_iff.mp ((Real.exp_pos _).trans_le h)

lemma Punct.growth (hz : Punct S z) (n : ℕ) :
    ∀ᶠ i in u, (‖z i‖ ^ n)⁻¹ ≤ Real.exp (((n : ℝ) + 1) * S.height i) := by
  filter_upwards [hz.radius, S.grows.eventually_ge_atTop 0] with i hi hi0
  rw [← inv_pow]
  calc
    _ ≤ Real.exp (S.height i) ^ n := by
      apply pow_le_pow_left₀ (by positivity)
      nth_rw 1 [← neg_neg (S.height i)]
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hi
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hi0)

lemma inj_alongArc
    (hg : G.SplitsWeights) (hh : H.SplitsWeights) (hd : G.Central H (M.map Int.cast))
    (ha : A.Inj B (M.map Int.cast)) (hz : Punct S z) :
    (alongArc u G A z).Inj K S (alongArc u H B z) (M.map (constGerm u)) := by
  obtain ⟨n, hn⟩ := ha
  refine sample_inj A.degree (fun i => A.basis (z i)) B.degree (fun i => B.basis (z i))
    hg hh hd (C := (n : ℝ) + 1) (by positivity) ?_
  filter_upwards [hz.through.eventually hn, hz.growth n] with i hi h
  obtain ⟨ha, P, hP, hR, hPn⟩ := hi
  exact ⟨ha, P, hP, hR, hPn.trans h⟩

lemma surj_alongArc
    (hg : G.SplitsWeights) (hh : H.SplitsWeights) (hd : G.Central H (M.map Int.cast))
    (ha : A.Surj B (M.map Int.cast)) (hz : Punct S z) :
    (alongArc u G A z).Surj K S (alongArc u H B z) (M.map (constGerm u)) := by
  obtain ⟨n, hn⟩ := ha
  refine sample_surj A.degree (fun i => A.basis (z i)) B.degree (fun i => B.basis (z i))
    hg hh hd (C := (n : ℝ) + 1) (by positivity) ?_
  filter_upwards [hz.through.eventually hn, hz.growth n] with i hi h
  obtain ⟨ha, P, hP, hR, hPn⟩ := hi
  exact ⟨ha, P, hP, hR, hPn.trans h⟩

lemma good_of_isBigO {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {x : ι → E} {y : ι → F} {q : Regime} {r : LogScale u}
    (h : x =O[u] y) (hy : r.Good q (seqGerm u y)) :
    r.Good q (seqGerm u x) := by
  have hy' : r.Good q (seqGerm u (fun i => ‖y i‖)) :=
    hy.map _ (fun _ => (Real.norm_of_nonneg (norm_nonneg _)).le)
  obtain ⟨c, hc⟩ := h.bound
  have hm : r.Good q (seqGerm u (fun i => c * ‖y i‖)) := by
    cases q
    · exact (r.sub_const c).toMild.mul hy'
    · exact (r.sub_const c).mul hy'
    · exact (r.sub_const c).mul_low hy'
    · exact (r.sub_const c).toMild.mul_tiny hy'
  apply hm.mono
  exact Germ.coe_le.mpr (hc.mono fun _ h => h.trans (Real.le_norm_self _))

lemma trail_near (h : A.Hol) {q : Regime} {r : LogScale u}
    (hz : Tendsto z u (𝓝 0)) (hgz : r.Good q (seqGerm u z)) :
    r.All q ((trail u A z).mat - (trail u A (fun _ => 0)).mat) := by
  rw [trail_mat, trail_mat, ← matrixGerm_sub]
  apply ramp_matrixGerm
  refine good_of_isBigO ?_ hgz
  have hb := h.differentiableAt.isBigO_sub
  simp only [sub_zero] at hb
  exact hb.comp_tendsto hz

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.Variation
