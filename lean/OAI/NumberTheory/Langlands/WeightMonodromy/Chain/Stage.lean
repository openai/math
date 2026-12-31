module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Windows
public import OAI.NumberTheory.Langlands.Bose.Body.BodyOps

/-!
# Stage for measuring a chain impulse

Temperature-plane shapes on both ends of a connector, before the
seam displacement; stage data do not include connector length.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set
open Bose
open scoped RealInnerProductSpace

namespace Job

open scoped Classical

variable (J : Job)

/-- Polygon surcharge zero on angular core. -/
def guardBody (s : Spot) : Body where
  pts :=
    {0, axis (J.face+1) - (s.c+J.γ) • axis J.face,
      (s.c-J.γ) • axis J.face - axis (J.face+1)}
  zero_mem := Finset.mem_insert_self ..

lemma guardBody_apply (s z) :
    J.guardBody s z = max 0 (|J.w z - s.c*J.x z| - J.γ*J.x z) := by
  rw [Body.apply_eq]
  have e (a b c : ℂ) (h : ({a,b,c} : Finset _).Nonempty) :
      ({a,b,c} : Finset _).sup' h (fun p => ⟪z,p⟫) =
        max ⟪z,a⟫ (max ⟪z,b⟫ ⟪z,c⟫) := by
    simp
  refine (e _ _ _ _).trans ?_
  simp only [inner_sub_right, real_inner_smul_right, inner_zero_right]
  simp_rw [real_inner_comm _ z]
  unfold w x proj
  rw [abs_eq_max_neg,← max_sub_sub_right]
  congr 2 <;> ring


lemma Leaf.inside {J} {s} (hs : Leaf J s) : |s.c| + J.angle ≤ 1 := by
  have a : (J.face,s.c-J.angle) ∈ J.zone s :=
    ⟨rfl,le_rfl,by dsimp; linarith [J.angle_pos]⟩
  have b : (J.face,s.c+J.angle) ∈ J.zone s :=
    ⟨rfl,a.2.2,le_rfl⟩
  rw [← le_sub_iff_add_le,abs_le]
  have l : -1 ≤ s.c-J.angle := (hs.sec.subset a).2.1
  have r : s.c+J.angle ≤ 1 := (hs.sec.subset b).2.2
  constructor <;> linarith

lemma x_dir {a : Angle} (ha : a.1 = J.face) : J.x (dir a) = 1 := by
  rw [x,← ha]; exact proj_dir a

lemma w_dir {a : Angle} (ha : a.1 = J.face) : J.w (dir a) = a.2 := by
  rw [w,← ha]; exact proj_next_dir a

def rear (R : ℝ) (s : Spot) := (R / (J.angle-J.γ)) • J.guardBody s

lemma rear_inside {R} (hR : 0 ≤ R) {s a} (ha : a ∈ J.core s) :
    J.rear R s (dir a) = 0 := by
  obtain ⟨hf,hc⟩ := J.t.mem_zone.mp ha
  rw [rear,Body.smul_apply _ _ (div_nonneg hR (sub_pos.mpr J.γ_lt).le),
    guardBody_apply,J.x_dir hf,J.w_dir hf,mul_one,mul_one,
    max_eq_left (sub_nonpos.mpr hc),mul_zero]

lemma rear_outside {R} (hR : 0 ≤ R) {s} (hs : J.Leaf s) {a} (ha : a ∈ arcOpen)
    (h : a ∉ J.zone s) :
    R ≤ J.rear R s (dir a) := by
  have b := sub_pos.mpr J.γ_lt
  have nn := div_nonneg hR b.le
  rw [rear,Body.smul_apply _ _ nn,guardBody_apply]
  apply (div_mul_cancel₀ R b.ne').symm.trans_le
  apply mul_le_mul_of_nonneg_left (le_max_of_le_right _) nn
  by_cases hf : a.1 = J.face
  · have e : J.angle < |a.2-s.c| :=
      lt_of_not_ge (fun hz => h (J.t.mem_zone.mpr ⟨hf,hz⟩))
    rw [J.x_dir hf,J.w_dir hf,mul_one,mul_one]
    linarith
  have hx : J.x (dir a) < 1 := proj_dir_lt _ ha (Ne.symm hf)
  have d := D_dir (arcOpen_subset_arc ha)
  have e : max |J.x (dir a)| |J.w (dir a)| = 1 :=
    (D_eq_max _ _).symm.trans d
  rcases max_choice |J.x (dir a)| |J.w (dir a)| with c | c
  · rw [e] at c
    have k : J.x (dir a) = -1 := by
      rcases abs_choice (J.x (dir a)) with f|f <;> linarith
    rw [k]
    have : J.angle ≤ 2 * J.γ := by
      rw [γ]
      linarith only [J.angle_pos,mul_le_mul_of_nonneg_right J.tiny J.angle_pos.le]
    linarith only [this,abs_nonneg (J.w (dir a) - s.c * (-1))]

  · have m : |s.c * J.x (dir a)| ≤ |s.c| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ((le_max_left ..).trans_eq e)
    rw [e] at c
    have f := abs_sub_le (J.w (dir a)) (s.c * J.x (dir a)) 0
    rw [sub_zero,sub_zero] at f
    linarith only [c,m,hs.inside,f,
      mul_le_of_le_one_right J.γ_pos.le hx.le]

end Job

namespace Stencil

variable {J : Job} (P : Stencil J)

structure Stage where
  R : ℝ
  rear : 0 ≤ R
  a : ℝ
  apos : 0 < a
  t : ℝ
  high : a * P.top ≤ t

variable {P}

structure Rig (P : Stencil J) extends Stage P where
  σ : ℝ
  gap : 0 < σ

namespace Stage

variable (S : Stage P)

def scale := S.a * J.T

lemma scale_pos : 0 < S.scale := mul_pos S.apos J.Tpos

lemma tpos : 0 < S.t := (mul_pos S.apos P.top_pos).trans_le S.high

/-- Base pad polygon. -/
def base : Body := .square S.t

/-- Input polygons, including rears. -/
def body (s : Spot) := S.base + S.a • J.rear S.R s

lemma base_apply (z) : S.base z = S.t * D z := Body.square_apply _ S.tpos.le

lemma body_apply (s z) :
    S.body s z = S.t * D z + S.a * J.rear S.R s z := by
  rw [body, Body.add_apply,Body.smul_apply _ _ S.apos.le,S.base_apply]

lemma body_ge (s z) : S.t * D z ≤ S.body s z := by
  rw [body_apply]
  exact le_add_of_nonneg_right (mul_nonneg S.apos.le (Body.nonneg ..))

lemma base_sub (s) : S.base.pts ⊆ (S.body s).pts := by
  intro z hz
  rw [body, Body.pts_add]
  exact Finset.mem_image₂.mpr ⟨_,hz,_,Body.zero_mem _,add_zero z⟩

def skyEx (z) := S.a * P.stagePad z
def seaEx (s v z) := S.a * P.crest s v z

/-- Pad total temperature. -/
def sky (z : ℂ) := S.base z + S.skyEx z

/-- Input total temperature (optional enhancement, v=T instead of 0). -/
def sea (s : Spot) (v : ℝ) (z : ℂ) := S.body s z + S.seaEx s v z

lemma scale_band {f lo hi} (h : Band lo hi f) :
    Band lo hi (fun z => S.a * f z) :=
  ⟨h.pos,h.pl.const_mul _, fun z => mul_nonneg S.apos.le (h.nonneg z),
    fun z hz => h.mem z (pos_of_mul_pos_right hz S.apos.le)⟩

variable {s : Spot} {v : ℝ}

lemma sky_band : Band J.bottom (4*J.Q) S.skyEx := S.scale_band P.pad_band

lemma sea_band (hs : J.Fit s) (hv : v ≤ J.H) :
    Band J.bottom (4*J.Q) (S.seaEx s v) := S.scale_band (P.crest_band hs hv)

lemma sky_in : InBand J.bottom (4*J.Q) S.base S.sky := S.sky_band.inBand _

lemma sea_in (hs : J.Fit s) (hv : v ≤ J.H) :
    InBand J.bottom (4*J.Q) (S.body s) (S.sea s v) := (S.sea_band hs hv).inBand _

lemma sky_ge (z) : S.t * D z ≤ S.sky z :=
  (S.base_apply _).symm.trans_le (S.sky_in.le z)

lemma sea_ge (s v z) : S.t * D z ≤ S.sea s v z :=
  (S.body_ge s z).trans (le_add_of_nonneg_right (mul_nonneg S.apos.le (P.crest_nn ..)))


lemma sea_enhance (s z) : S.sea s 0 z ≤ S.sea s J.T z :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.crest_v s J.Tpos.le z) S.apos.le)

lemma sea_small (hs : J.Fit s) (v z) (hz : D z ≤ 2*J.Q) (i : P.points) :
    S.t * D z + S.a * (P.line s i (D z) + v*i.val) ≤ S.sea s v z := by
  rw [sea,seaEx,P.crest_at hs v hz]
  exact add_le_add (S.body_ge ..) (mul_le_mul_of_nonneg_left
    ((add_le_add (P.line_ray ..) le_rfl).trans (P.G_ray ..)) S.apos.le)

lemma sky_top (z) : S.sky z ≤ S.base z + S.a * P.top :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.pad_top z) S.apos.le)

end Stage
end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
