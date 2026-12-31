module

public import OAI.NumberTheory.Langlands.Velocity
import OAI.CategoryTheory.Langlands.VelocitySeed
import OAI.NumberTheory.Langlands.LocalFlare
import OAI.NumberTheory.Langlands.Tits.TitsBT
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.IsSolarOps
import OAI.Geometry.Langlands.RecognitionClosure
import OAI.NumberTheory.Langlands.RecognitionLevel
import OAI.NumberTheory.Langlands.RankHomGrid

import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.VelocityLaws
import OAI.NumberTheory.Langlands.Score2.ScoreBT
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Proof of the velocities theorem

Via recognition of the Tits cone of a formal BT cell. The heart is
the lamp identification: each generic cut gives an indicator ray by
the chip (elementary modification). Conversely any lamp gives a
compatible flat family of subbundles in finite windows; this recovers
a generic cut. This step uses the completed formal calculus, not just
BT geometry.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.VelocityProof

open CategoryTheory.Langlands Geometry.Langlands

universe u
open scoped Ac
open EBT CForm

attribute [local instance] BT.cat

attribute [local instance] recognitionAPI

section
variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P : FG C} (L : LForm P)

theorem solar (x : L.Cell) : IsSolar 0 x (fun ξ : Tits L.Cell => ξ.ray x 1) where
  norm ξ := by rw [← dist_eq_d₂, ← dist_eq_d₂,Tits.dist_ray_base _ _ zero_le_one,one_mul]
  map_shift ξ t := by rw [Tits.shift_ray _ _ _ zero_le_one,one_mul]
  monotone _ _ h := Tits.ray_mono h _ _

def chipDir (U : Sb P) : Tits L.Cell := chipRay U _

theorem rkChip (U : Sb P) : rk (chipDir L U) = rk U := by
  have h := Tits.rk_ray (chipDir L U) 0 zero_le_one
  change rk (chipPath U _ 1) = _ at h
  rw [rk_chipPath _ _ zero_le_one] at h; linarith

def light (U : Sb P) : Lamp (Tits L.Cell) where
  val := chipDir L U
  isLamp := by
    constructor
    · intro x t; rw [Tits.zero_ray]; exact le_chip ..
    · intro x t; rcases le_total t 0 with ht|ht
      · rw [Tits.ray_nonpos _ _ ht,Tits.ray_nonpos _ _ ht]
      rw [Tits.shift_ray _ _ _ ht,Tits.zero_ray,mul_one]
      exact chip_bounds _ _ ht
    · let x := (0 : L.Cell)
      rw [Tits.rk_zero,sub_zero,rkChip,← (solar L x).gap_base]
      rw [Cell.gap_eq]
      change (egap (chip x.val U 1) (eshift x.val _)).toReal = _
      have h := egap_chip_call U x.val (s := 0) (t := 1) (u := 1/2) le_rfl (by norm_num)
      rw [chip_nonpos _ _ le_rfl,zero_add] at h
      rw [h]
      let p := (0 : Cell (restrict U.incl_monic x.val))
      change (egap (shift p 1).val (shift p _).val).toReal = _
      rw [← Cell.gap_eq,gap,inf_eq_right.mpr (shift_mono le_rfl (by norm_num)),rk_shift,rk_shift]
      have h : BT.mass (Cell (restrict U.incl_monic x.val)) = rk U := LForm.mass
      rw [h]; ring

def lightEmb : Sb P ↪o Lamp (Tits L.Cell) :=
  OrderEmbedding.ofMapLEIff (light L) fun U V => by
    constructor
    · intro h
      exact (LForm.chipPath_le_iff U V L).mp fun t _ => Tits.ray_mono (show chipDir L U ≤ chipDir L V from h) 0 t
    · intro h x t
      exact chip_mono _ _ le_rfl h le_rfl

omit [GenericSeed] in
private theorem scale_ind {R : Type*} [CompleteLattice R] [Ranked R] [CutOK R]
    (a : R) (d t : ℝ) (hd : 0 ≤ d) :
    ((Score2.ind a).scale d).ge t = if t ≤ 0 then ⊤ else if t ≤ d then a else ⊥ := by
  rcases hd.eq_or_lt with rfl|hd
  · rw [Score2.toScore_scale,Score.scale_neg_or_zero _ le_rfl,Score.zero_def,Score.ge_constant]; split <;> rfl
  simp [Score.ge_scale _ hd, div_le_iff₀ hd]

theorem trunc (a : Lamp (Tits L.Cell)) (d e : ℝ) (hd : 0 ≤ d) (h : d ≤ e) :
    dilate d a.val = shift (dilate e a.val) (d-e) ⊔ shift 0 0 := by
  rw [shift_zero]
  apply (recognition _).injective
  rw [map_sup,recognition_shift,recognition_zero,recognition_dilate,recognition_dilate,recognition_lamp]
  apply Score2.ext
  funext t
  rw [scale_ind _ _ _ hd,Score2.toScore_sup,Score.ge_sup,Score2.toScore_addConst,Score.ge_addConst,
    scale_ind _ _ _ (hd.trans h),Score2.toScore_zero,Score.zero_def,Score.ge_constant]
  split
  · exact (sup_eq_right.mpr le_top).symm
  rw [sup_bot_eq, ite_eq_right (show ¬ t - (d-e) ≤ 0 by linarith), ]
  simp only [show t-(d-e) ≤ e ↔ t ≤ d by constructor <;> intro <;> linarith]

open _root_.Filter in
theorem surj : Function.Surjective (lightEmb L) := by
  intro a
  let y := a.val.ray 0
  have h d (hd : 0 ≤ d) : 0 ≤ y d ∧ y d ≤ shift 0 d ∧ rk (y d) = d * rk a.val := by
    have l := Tits.ray_mono a.nonneg 0 d
    have r := Tits.ray_mono a.le_one 0 d
    rw [Tits.zero_ray] at l; rw [Tits.shift_ray _ _ _ hd,Tits.zero_ray,mul_one] at r
    exact ⟨l,r, by simp only [y,Tits.rk_ray _ _ hd,Cell.rk_zero,zero_add]⟩
  have k d e (hd : 0 ≤ d) (he : d ≤ e) : y d = shift (y e) (d-e) ⊔ 0 := by
    have z := (solar L 0).map_sup_base (shift (dilate e a.val) (d-e)) 0
    rw [← trunc _ _ _ _ hd he,Tits.dilate_ray _ _ _ hd,Tits.shift_ray _ _ _ zero_le_one,
      Tits.dilate_ray _ _ _ (hd.trans he),one_mul,mul_one,mul_one,shift_zero] at z
    exact z
  obtain ⟨U,hU⟩ := flare_path y _ h k
  refine ⟨U,Lamp.ext ?_⟩
  change chipDir L U = _
  rw [← dist_eq_zero]
  apply tendsto_nhds_unique (Tits.tendsto_ratio _ _ 0 0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  change 0 = dist (chipPath _ _ _) (y _) / _
  rw [hU _ ht,dist_self,zero_div]

def lamps : Sb P ≃o Lamp (Tits L.Cell) :=
  OrderIso.ofSurjective _ (surj L)

theorem rk_lamps (U : Sb P) : rk (lamps L U) = rk U := by
  rw [Lamp.rk_eq,Tits.rk_zero,sub_zero]
  exact rkChip L U

end

variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P : FG C} (L : LForm P)

def rankMap {R S : Type*} [CompleteLattice R] [Ranked R] [CompleteLattice S] [Ranked S]
    (e : R ≃o S) (h : ∀ a, rk (e a) = rk a) : RankHom R S where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' a := by rw [one_mul]; exact h _

def rmap := rankMap (lamps L) (rk_lamps L)
def invmap := rankMap (lamps L).symm fun a => by rw [← rk_lamps L,OrderIso.apply_symm_apply]

def fly (F : Score2 (Sb P)) : Tits L.Cell :=
  (recognition _).symm ((rmap L).mapScore2 F)

theorem isom : Isometry (fly L) := by
  refine isometry_iff_dist_eq.mpr fun F G => ?_
  rw [fly,fly,dist_recognition_symm]
  change Score.d2 ((rmap L).mapScore _) ((rmap L).mapScore _) = _
  rw [RankHom.d2_mapScore, show (rmap L).scale = 1 from rfl,Real.sqrt_one,one_mul]; rfl

theorem onto : Function.Surjective (fly L) := by
  intro ξ
  refine ⟨(invmap L).mapScore2 (recognition _ ξ), (recognition _).injective ?_⟩
  rw [fly,OrderIso.apply_symm_apply]
  exact Score2.ext (funext fun _ => (lamps L).apply_symm_apply _)


theorem scale (F : Score2 (Sb P)) (t : ℝ) :
    fly L (F.scale t) = dilate t (fly L F) := by
  rw [fly,fly,← recognition_symm_scale]
  congr 1
  exact Score2.toScore_injective ((rmap L).mapScore_scale ..)

theorem addConst (F : Score2 (Sb P)) (t : ℝ) :
    fly L (F.addConst t) = shift (fly L F) t := by
  rw [fly,fly,← recognition_symm_addConst]
  congr 1
  exact Score2.toScore_injective ((rmap L).mapScore_addConst ..)

theorem ind (U : Sb P) : fly L (.ind U) = chipDir L U := by
  have h : (rmap L).mapScore2 (.ind U) = Score2.ind (lamps L U) :=
    Score2.toScore_injective ((rmap L).mapScore_ind _)
  rw [fly,h,recognition_symm_ind]; rfl

theorem law (x : L.Cell) (F : Score2 (Sb P)) :
    displacement x ((fly L F).ray x 1) = F.law := by
  rw [(solar L x).displacement_base,← law_recognition,fly,OrderIso.apply_symm_apply]
  rw [RankHom.toScore_mapScore2,RankHom.law_mapScore, show (rmap L).scale = 1 from rfl,
    ENNReal.ofReal_one,one_smul]

def iso : Score2 (Sb P) ≃ᵢ Tits L.Cell where
  toEquiv := Equiv.ofBijective (fly L) ⟨(isom L).injective,onto L⟩
  isometry_toFun := isom L

def seed (P : FG C) : VelocitySeed P where
  iso := iso
  law := law
  scale L x F t := by
    change _ = (fly L _).ray _ _
    rw [scale, ← dilate_clamp,Tits.dilate_ray _ _ _ (le_max_right ..),mul_one]
    rcases le_total t 0 with ht|ht
    · rw [max_eq_right ht,Tits.ray_nonpos _ _ ht,Tits.ray_zero]
    · rw [max_eq_left ht]; rfl
  plateau L x F := by
    refine plateau_of_chip _ (fun G => ((fly L G).ray x 1).val) ?_ ?_ ?_ _
    · have h : LipschitzWith 1 (fun ξ : Tits L.Cell => ξ.ray x 1) :=
        lipschitzWith_iff_dist_le_mul.mpr fun _ _ => by push_cast; exact Tits.dist_ray_le _ _ _ zero_le_one
      exact Cell.continuous_val.comp (h.continuous.comp (isom L).continuous)
    · intro G H h
      have k : fly L G ≤ fly L H :=
        (recognition _).symm.monotone ((rmap L).mapScore_mono h)
      exact Tits.ray_mono k _ _
    · intro U d a hd
      rw [addConst,scale,ind,Tits.shift_ray _ _ _ zero_le_one,Tits.dilate_ray _ _ _ hd.le,
          one_mul,mul_one]; rfl

end OAI.NumberTheory.Langlands.VelocityProof

namespace OAI.NumberTheory.Langlands

/-- Proof of the velocities theorem. -/
public theorem velocityKit : VelocityKit where
  ex P := ⟨(VelocityProof.seed P).data⟩

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.LForm

universe u
variable [GenericKit.{u}] [VelocityKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C] {P : FG C} {A : FB C}
variable {L : LForm P} (a : L.Chart A)

private theorem solar (x : L.Cell) : IsSolar 0 x (fun F => (L.velocity F).ray x 1) where
  norm F := by
    rw [← dist_eq_d₂, ← dist_eq_d₂, Tits.dist_ray_base _ _ zero_le_one,
      one_mul, ← L.velocity_zero, L.velocity.dist_eq]
  map_shift F t := by
    rw [Score2.shift_eq,velocity_addConst_ray _ _ _ zero_le_one,one_mul]
  monotone _ _ h := mono_velocity_ray h le_rfl _

open CForm

theorem bounded_of_scalar (x : L.Cell) (F : Score2 (Sb P))
    (h : IsScalarBound x ((L.velocity F).ray x 1)) : F.Bounded := by
  obtain ⟨t,l,r⟩ := h
  let f G := (L.velocity G).ray x 1
  have s : IsSolar 0 x f := solar x
  have a (t : ℝ) : BT.shift (0 : Score2 (Sb P)) t = Score2.constant t := by
    rw [Score2.shift_eq]
    apply Score2.ext
    funext b
    simp [Score.zero_def]
  refine ⟨-t,t,?_,?_⟩
  · have k := s.map_sup_base F (-t)
    rw [sup_comm,sup_comm (f F),← s.map_shift_base] at k
    change Score2.constant _ ≤ F
    rw [← a, ← gap_eq_zero, ← (s.gap_eq_iff_map_sup ..).mpr k,s.map_shift_base,gap_eq_zero]
    exact l
  · change F ≤ Score2.constant _
    rw [← a,← gap_eq_zero, ← s.gap_base, gap_eq_zero]
    exact r

/-- Restricting the velocities theorem to bounded-lattice rays. -/
public theorem Chart.velocity_bounded (T : BL A) (F : Score2 (Sb P)) :
    (∀ t, ∃ U, a.embed U = (L.velocity F).ray (a.embed T) t) ↔ F.Bounded := by
  constructor
  · intro h
    refine bounded_of_scalar (a.embed T) _ ((a.scalar_embed T).symm.trans ?_)
    obtain ⟨U,e⟩ := h 1; rw [← e]; exact a.scalar_embed U
  · intro h t
    obtain ⟨U,k⟩ := a.exists_advance T (F := F.scale t) (h.scale t)
    exact ⟨U,EBT.Cell.ext (by rw [velocity_ray_val]; exact k)⟩

end OAI.NumberTheory.Langlands.LForm
