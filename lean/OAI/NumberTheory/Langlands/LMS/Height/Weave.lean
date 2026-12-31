module

public import OAI.NumberTheory.Langlands.LMS.Recognition
public import OAI.NumberTheory.Langlands.ScoreTensorGrid
public import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Intersection and union as bi-affine blends

In a generic metric system (cone), apply two possible blends to two points, by
the functional calculus of pairs of scores. On lamps these reduce to intersection
and union. They are bi-affine on the unit square; this will be crucial to proving
the height identities.

Replacing the grid steps of SP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Height.Weave

open Combinatorics.Langlands Geometry.Langlands

open Set MeasureTheory Filter

/-- Intersection (`false`) or union (`true`) of probabilities. -/
def raw (v : Bool) (x y : ℝ) := if v then 1 - (1 - x) * (1 - y) else x * y

def clamp (x : ℝ) : ℝ := max 0 (min 1 x)

def blend (v : Bool) (p : ℝ × ℝ) := raw v (clamp p.1) (clamp p.2)

/-- Derivative w.r.t. other variable. -/
def coef (v : Bool) (x : ℝ) := if v then 1 - x else x

theorem coef_mem (v) {x} (hx : x ∈ Icc (0 : ℝ) 1) : coef v x ∈ Icc (0 : ℝ) 1 := by
  rw [coef]
  split
  · exact ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  · exact hx

theorem clamp_mem (x) : clamp x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

theorem clamp_of_mem {x} (hx : x ∈ Icc (0 : ℝ) 1) : clamp x = x := by
  rw [clamp, min_eq_right hx.2, max_eq_right hx.1]

theorem blend_of_mem (v) {x y} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    blend v (x, y) = raw v x y := by
  simp only [blend, clamp_of_mem hx, clamp_of_mem hy]

theorem blend_mono (v) : Monotone (blend v) := by
  have hc : Monotone clamp := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)
  intro p q h
  unfold blend raw
  split
  · apply sub_le_sub_left
    exact mul_le_mul (sub_le_sub_left (hc h.1) _) (sub_le_sub_left (hc h.2) _)
      (sub_nonneg.mpr (clamp_mem _).2) (sub_nonneg.mpr (clamp_mem _).2)
  · exact mul_le_mul (hc h.1) (hc h.2) (clamp_mem _).1 (clamp_mem _).1

theorem blend_continuous (v) : Continuous (blend v) := by
  unfold blend raw clamp
  cases v <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem blend_mem (v p) : blend v p ∈ Icc (0 : ℝ) 1 := by
  have e : (clamp p.1, clamp p.2) ∈ Icc ((0, 0) : ℝ × ℝ) (1, 1) :=
    ⟨⟨(clamp_mem _).1, (clamp_mem _).1⟩, ⟨(clamp_mem _).2, (clamp_mem _).2⟩⟩
  have e0 : blend v (0, 0) = 0 := by simp [blend, clamp, raw]
  have e1 : blend v (1, 1) = 1 := by simp [blend, clamp, raw]
  have ep : blend v (clamp p.1, clamp p.2) = blend v p :=
    blend_of_mem v (clamp_mem _) (clamp_mem _)
  rw [← ep, ← e0, ← e1]
  exact ⟨blend_mono v e.1, blend_mono v e.2⟩

section

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

def waveScore (v : Bool) (F H : Score L) := F.map2 H (blend v) (blend_mono v)

theorem realizes_waveScore {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] {K : Grid Ω L}
    {F H : Score L} {f g : Ω → ℝ} (v) (hf : K.Realizes F f) (hg : K.Realizes H g) :
    K.Realizes (waveScore v F H) (fun ω => blend v (f ω, g ω)) :=
  hf.map2 hg _ (blend_mono v) (blend_continuous v)

theorem inRange_waveScore (v) (F H : Score L) : (waveScore v F H).InRange 0 1 :=
  ((realizes_waveScore v (F.realizes_fst H) (F.realizes_snd H)).inRange_iff _ _).mpr
    (Eventually.of_forall fun _ => blend_mem _ _)

theorem waveScore_ind (v : Bool) (x y : L) :
    waveScore v (.ind x) (.ind y) =
      if v then Score.ind x ⊔ Score.ind y else Score.ind x ⊓ Score.ind y := by
  let K := (Score.ind x).pairGrid (.ind y)
  have h : K.Realizes (.ind x) Prod.fst := Score.realizes_fst ..
  have g : K.Realizes (.ind y) Prod.snd := Score.realizes_snd ..
  have hx := K.realizes_ind (h.event_ge 1)
  have hy := K.realizes_ind (g.event_ge 1)
  rw [h.cut_ge, Score.ge_ind, ite_eq_right (by norm_num), ite_eq_left le_rfl] at hx
  rw [g.cut_ge, Score.ge_ind, ite_eq_right (by norm_num), ite_eq_left le_rfl] at hy
  cases v
  · exact ((realizes_waveScore _ hx hy).eq_iff (hx.inf hy)).mpr
      (Eventually.of_forall fun p => by
        simp only [indicator, blend, raw, clamp, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num)
  · exact ((realizes_waveScore _ hx hy).eq_iff (hx.sup hy)).mpr
      (Eventually.of_forall fun p => by
        simp only [indicator, blend, raw, clamp]
        split_ifs <;> norm_num)

end

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] [RecognitionAPI.{u}] {G : LMS C} [G.Cone]
  {A B : Row C}

def wave (v : Bool) (x y : G A) : G A :=
  (recognition _).symm
    ⟨_, Score.Bounded.l2 ⟨_, _, inRange_waveScore v (recognition _ x) (recognition _ y)⟩⟩

theorem recognition_wave (v) (x y : G A) :
    (recognition _ (wave v x y)).toScore = waveScore v (recognition _ x) (recognition _ y) := by
  rw [wave, OrderIso.apply_symm_apply]

theorem wave_of_lamp (v : Bool) {x y : G A} (hx : IsLamp x) (hy : IsLamp y) :
    wave v x y = if v then x ⊔ y else x ⊓ y := by
  apply (recognition _).injective
  apply Score2.toScore_injective
  let a : Lamp (G A) := ⟨x, hx⟩
  let b : Lamp (G A) := ⟨y, hy⟩
  change (recognition _ (wave v a.val b.val)).toScore =
    (recognition _ (if v then a.val ⊔ b.val else a.val ⊓ b.val)).toScore
  rw [recognition_wave, recognition_lamp, recognition_lamp, Score2.toScore_ind,
    Score2.toScore_ind, waveScore_ind]
  split
  · rw [SupHomClass.map_sup, recognition_lamp, recognition_lamp]; rfl
  · rw [InfHomClass.map_inf, recognition_lamp, recognition_lamp]; rfl

theorem act_wave (e : A.Iso B) (v : Bool) (x y : G A) :
    G.act e (wave v x y) = wave v (G.act e x) (G.act e y) := by
  apply (recognition _).injective
  apply Score2.toScore_injective
  rw [G.recognition_act, recognition_wave, recognition_wave, G.recognition_act,
    G.recognition_act, waveScore, waveScore, RankHom.mapScore_map2]

theorem mul_wave_zero (B : Row C) (v : Bool) (x y : G A) :
    G.mul (wave v x y) (0 : G B) = wave v (G.mul x 0) (G.mul y 0) := by
  apply (recognition _).injective
  apply Score2.toScore_injective
  rw [G.recognition_mul_zero, recognition_wave, recognition_wave, G.recognition_mul_zero,
    G.recognition_mul_zero, waveScore, waveScore, RankHom.mapScore_map2]

theorem mul_zero_wave (B : Row C) (v : Bool) (x y : G A) :
    G.mul (0 : G B) (wave v x y) = wave v (G.mul 0 x) (G.mul 0 y) := by
  apply (recognition _).injective
  apply Score2.toScore_injective
  rw [G.recognition_zero_mul, recognition_wave, recognition_wave, G.recognition_zero_mul,
    G.recognition_zero_mul, waveScore, waveScore, RankHom.mapScore_map2]

abbrev windows (x : G A) : Prop := x ∈ Icc 0 (shift 0 1)

omit [RecognitionAPI.{u}] [G.Cone] in
theorem rk_mem {x : G A} (hx : windows x) : rk x ∈ Icc (0 : ℝ) 1 :=
  ⟨by simpa using rk_mono hx.1, by simpa [rk_shift] using rk_mono hx.2⟩

def halfMix {X : Type*} [MetricSpace X] [Zero X] (x y : X) :=
  dilate (1/2) (coneAdd x y)

variable {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]

abbrev Model (K : Grid Ω (Lamp (G A))) (x : G A) (f : Ω → ℝ) : Prop :=
  K.Realizes (recognition _ x) f

namespace Model

variable {K : Grid Ω (Lamp (G A))} {x y : G A} {f g : Ω → ℝ}
    (hf : Model K x f) (hg : Model K y g)

include hf

theorem ae_mem (hx : windows x) : ∀ᵐ ω ∂K.law, f ω ∈ Icc (0 : ℝ) 1 := by
  apply (hf.inRange_iff ..).mp
  have h₁ := (recognition _).monotone hx.1
  have h₂ := (recognition _).monotone hx.2
  rw [recognition_zero] at h₁
  rw [recognition_shift, recognition_zero, Score2.zero_addConst_eq] at h₂
  exact ⟨h₁, h₂⟩

theorem mean : rk x = ∫ ω, f ω ∂K.law := by
  rw [← Grid.Realizes.mean hf, mean_recognition, G.rk_zero, sub_zero]

theorem move (s : ℝ) : Model K (shift x s) (fun ω => f ω + s) := by
  rw [Model, recognition_shift]
  exact hf.addConst _

theorem dil {s : ℝ} (hs : 0 ≤ s) : Model K (dilate s x) (fun ω => s * f ω) := by
  rw [Model, recognition_dilate]
  exact hf.scale hs

include hg

theorem plus : Model K (coneAdd x y) (fun ω => f ω + g ω) := by
  rw [Model, recognition_coneAdd]
  exact hf.add hg

theorem mix : Model K (halfMix x y) (fun ω => 1/2 * (f ω + g ω)) :=
  (plus hf hg).dil (by norm_num)

theorem waveModel (v : Bool) : Model K (wave v x y) (fun ω => blend v (f ω, g ω)) := by
  rw [Model, recognition_wave]
  exact realizes_waveScore v hf hg

theorem ext (h : f =ᵐ[K.law] g) : x = y :=
  (recognition _).injective (Score2.toScore_injective ((hf.eq_iff hg).mpr h))

theorem dist_sq : dist x y ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂K.law := by
  rw [← dist_recognition, Score2.dist_eq, hf.d2 hg,
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

end Model

theorem Model.zero (K : Grid Ω (Lamp (G A))) : Model K 0 (fun _ => 0) := by
  rw [Model, recognition_zero]
  exact K.realizes_zero

abbrev board (x : G A) := (recognition _ x).grid

theorem model_board (x : G A) : Model (board x) x (fun r => r) :=
  Score.realizes _

variable {Ω₁ Ω₂ : Type*} [PartialOrder Ω₁] [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁]
  [UpperCodes Ω₁] [PartialOrder Ω₂] [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂]
  [UpperCodes Ω₂] [G.Pure]

abbrev product (H : Grid Ω₁ (Lamp (G A))) (K : Grid Ω₂ (Lamp (G B))) :=
  (G.lampPair A B).tensorGrid H K

theorem Model.productModel {H : Grid Ω₁ (Lamp (G A))} {K : Grid Ω₂ (Lamp (G B))}
    {x : G A} {y : G B} {f : Ω₁ → ℝ} {g : Ω₂ → ℝ}
    (hf : Model H x f) (hg : Model K y g) :
    Model (product H K) (G.mul x y) (fun p => f p.1 + g p.2) := by
  rw [Model, G.recognition_mul]
  exact hf.tensor _ hg

theorem Model.row {H : Grid Ω₁ (Lamp (G A))} (K : Grid Ω₂ (Lamp (G B)))
    {x : G A} {f : Ω₁ → ℝ} (hf : Model H x f) :
    Model (product H K) (G.mul x 0) (fun p => f p.1) := by
  simpa only [add_zero] using hf.productModel (Model.zero K)

theorem Model.column (H : Grid Ω₁ (Lamp (G A))) {K : Grid Ω₂ (Lamp (G B))}
    {y : G B} {g : Ω₂ → ℝ} (hg : Model K y g) :
    Model (product H K) (G.mul 0 y) (fun p => g p.2) := by
  simpa only [zero_add] using (Model.zero H).productModel hg

end OAI.NumberTheory.Langlands.LMS.Height.Weave
