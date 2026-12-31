module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Energy
public import OAI.NumberTheory.Langlands.Bose.Energy

/-!
# Window profiles and PL barriers

Temperature-plane windows for K4. Inputs use a PL majorant obtained
by smoothing the upper energy cutoff. The same input windows permit
an enhancement; both are compactly supported away from zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set
open Bose
open scoped RealInnerProductSpace

namespace Job

def longitudinal (J : Job) : ℂ →ₗ[ℝ] ℝ := innerₗ ℂ (axis J.face)
def lateral (J : Job) : ℂ →ₗ[ℝ] ℝ := innerₗ ℂ (axis (J.face + 1))

def x (J : Job) (z : ℂ) := proj J.face z
def w (J : Job) (z : ℂ) := proj (J.face + 1) z
def bearing (J : Job) (z : ℂ) : Angle := (J.face,J.w z / J.x z)

lemma x_le (J : Job) (z) : J.x z ≤ D z := proj_le_D ..

lemma radius_eq (J : Job) {z} (hx : 0 < J.x z) (hb : J.bearing z ∈ arc) :
    D z = J.x z := by
  have h : |J.w z / J.x z| ≤ 1 := mem_arc.mp hb
  rw [abs_div,abs_of_pos hx,div_le_one hx] at h
  calc D z = max |J.x z| |J.w z| := D_eq_max ..
       _ = _ := by rw [abs_of_pos hx,max_eq_left h]

end Job


lemma convexBody (B : Body) : IsAffSup B :=
  (IsAffSup.sup' B.nonempty (fun p _ =>
    (IsAffSup.linear (innerₗ ℂ p)).congr (fun z => real_inner_comm z p))).congr
      (fun z => (B.apply_eq z).symm)

lemma convexD : IsAffSup D :=
  (convexBody (.square 1)).congr fun z => by rw [Body.square_apply z zero_le_one,one_mul]

namespace Stencil

variable {J : Job} (P : Stencil J)

variable {s : Spot}

lemma G_mono (hs : J.Fit s) (v) : Monotone (P.G s v) := by
  intro x y hxy
  have d := sub_nonneg.mpr hxy
  apply max_le
  · apply le_max_of_le_left
    exact mul_le_mul_of_nonneg_left (by
      linarith only [div_le_div_of_nonneg_right hxy hs.pos.le]) J.Epos.le
  · apply P.env_le (P.G_nn s v y)
    intro i
    apply le_trans _ (P.G_ray s v y i)
    apply add_le_add _ le_rfl
    have c : P.M ≤ P.L * i.val := by
      linarith only [P.small,P.Mpos,le_mul_of_one_le_right P.Lpos.le (P.one i)]
    have de : P.dev s i x ≤ P.dev s i y + (y-x) := by
      refine max_le (add_nonneg (P.dev_nn ..) d) ?_
      have a := abs_sub_le x y (s.q*i.val)
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at a
      have b : |y-s.q*i.val| - s.q*P.d ≤ P.dev s i y := le_max_right ..
      linarith only [a,b]
    unfold ray line
    linarith only [mul_le_mul_of_nonneg_right c d,mul_nonneg P.Mpos.le d,
      mul_le_mul_of_nonneg_left de P.Mpos.le]

section PL

variable {F : Type} [AddCommGroup F] [Module ℝ F]

lemma convex_env {f : F → P.points → ℝ} (h : ∀ i, IsAffSup (fun z => f z i)) :
    IsAffSup (fun z => P.env (f z)) :=
  .max (.const _) (.sup' _ (fun i _ => h i))

lemma pl_env {f : F → P.points → ℝ} (h : ∀ i, IsPL (fun z => f z i)) :
    IsPL (fun z => P.env (f z)) :=
  .max (.const _) (.sup' _ (fun i _ => h i))

variable (x w u : F →ₗ[ℝ] ℝ)

lemma convex_abs (c : ℝ) : IsAffSup (fun z => |x z - c|) :=
  ((IsAffSup.linear x).add (.const (-c))).max
    (((IsAffSup.linear (-x)).add (.const c)).congr (fun z => by simp; ring))

lemma convex_dev (s i) : IsAffSup (fun z => P.dev s i (x z)) :=
  .max (.const _) ((convex_abs x _).add (.const _))

lemma convex_guard (g s i) :
    IsAffSup (fun z => P.guard g s i (x z) (w z) (u z)) := by
  have h : IsAffSup (fun z => |u z|) := by simpa using convex_abs u 0
  exact (P.convex_dev x s i).max
    ((((convex_abs w _).add (.const _)).add (.const _)).max
    ((h.add (.const _)).add (.const _)))

lemma convex_line (s i) :
    IsAffSup (fun z => P.line s i (x z)) :=
  (((IsAffSup.linear x).const_mul (by norm_num : (0:ℝ) ≤ 2)).add (.const _)).const_mul
    (mul_nonneg P.Lpos.le (P.pos i).le)

lemma convex_bar (g s i) : IsAffSup (fun z => P.bar g P.M s i (x z) (w z) (u z)) :=
  (P.convex_line x s i).add ((P.convex_guard x w u g s i).const_mul P.Mpos.le)

lemma convex_G (s v) : IsAffSup (fun z => P.G s v (x z)) := by
  apply IsAffSup.max
  · have h : IsAffSup (fun z => x z / s.q) :=
      (IsAffSup.linear (s.q⁻¹ • x)).congr (fun z => by simp [div_eq_inv_mul])
    exact ((h.const_mul (by norm_num : (0:ℝ) ≤ 2)).add (.const _)).const_mul J.Epos.le
  · exact P.convex_env (fun i => ((P.convex_line x s i).add
      ((P.convex_dev x s i).const_mul P.Mpos.le)).add (.const _))

lemma pl_pad (v) : IsPL (fun z => P.pad v (x z) (w z)) :=
  P.pl_env (fun i =>
    ((P.convex_line x J.last i).isPL.add (.const _)).min
      (((IsPL.const P.d).sub (P.convex_guard x w 0 J.γ J.last i).isPL).const_mul _))

end PL

lemma convex_radial (hs : J.Fit s) (v) : IsAffSup (fun z => P.G s v (D z)) := by
  have h (f : Face) : IsAffSup (fun z => P.G s v (proj f z)) :=
    P.convex_G (innerₗ ℂ (axis f)) s v
  refine (IsAffSup.iSup h).congr ?_
  intro z
  refine le_antisymm (ciSup_le fun i => P.G_mono hs v (proj_le_D i z)) ?_
  obtain ⟨i,hi⟩ := exists_proj_eq_D z
  rw [← hi]
  exact Finite.le_ciSup (fun i => P.G s v (proj i z)) i

/-- Input PL excess (before scaling), cut off at large radius. -/
def crest (s : Spot) (v : ℝ) (z : ℂ) :=
  min (P.G s v (D z)) (P.G s v (2*J.Q) * (3*J.Q - D z)⁺)

/-- Pad PL excess. -/
def stagePad (z : ℂ) := P.pad J.T (J.x z) (J.w z)

variable {v : ℝ} {z : ℂ}

lemma crest_le (s v z) : P.crest s v z ≤ P.G s v (D z) := min_le_left ..

lemma crest_nn (s v z) : 0 ≤ P.crest s v z :=
  le_min (P.G_nn ..) (mul_nonneg (P.G_nn ..) (posPart_nonneg _))

lemma crest_at (hs : J.Fit s) (v) (hz : D z ≤ 2*J.Q) :
    P.crest s v z = P.G s v (D z) :=
  min_eq_left ((P.G_mono hs v hz).trans (le_mul_of_one_le_right (P.G_nn ..)
    (le_max_of_le_left (by linarith [J.Q_ge]))))

lemma crest_v {v'} (s) (hv : v ≤ v') (z) :
    P.crest s v z ≤ P.crest s v' z :=
  min_le_min (P.G_v s hv _) (mul_le_mul_of_nonneg_right (P.G_v s hv _) (posPart_nonneg _))

lemma crest_band (hs : J.Fit s) (hv : v ≤ J.H) :
    Band J.bottom (4*J.Q) (P.crest s v) where
  pos := J.bottom_pos
  pl := (P.convex_radial hs v).isPL.min
    ((((IsPL.const _).sub convexD.isPL).posPart).const_mul _)
  nonneg := P.crest_nn s v

  mem z hz := by
    obtain ⟨a,b⟩ := lt_min_iff.mp hz
    constructor
    · exact lt_of_not_ge fun h => a.ne' (P.G_bottom hs hv ((abs_of_nonneg (D_nonneg z)).trans_le h))
    · have p := (lt_max_iff.mp (pos_of_mul_pos_right b (P.G_nn ..))).resolve_right (lt_irrefl _)
      linarith only [p,J.Qpos]

lemma pad_radius {z} (h : 0 < P.stagePad z) :
    D z = J.x z ∧ 1 < D z ∧ D z < J.Q ∧ J.bearing z ∈ J.home := by
  obtain ⟨a,b,c⟩ := P.pad_support h
  have e := J.radius_eq (zero_lt_one.trans a)
    (face_subset_arc _ (J.home_sec.subset c))
  rw [e]; exact ⟨rfl,a,b,c⟩

lemma pad_band : Band J.bottom (4*J.Q) P.stagePad where
  pos := J.bottom_pos
  pl := P.pl_pad J.longitudinal J.lateral _
  nonneg _ := P.pad_nn ..
  mem z h :=
    have r := P.pad_radius h
    ⟨(J.bottom_le.trans J.αle).trans_lt r.2.1,
     r.2.2.1.trans (by linarith only [J.Qpos])⟩

lemma pad_line {z} (h : 0 < P.stagePad z) :
    ∃ i, P.stagePad z ≤ P.line J.last i (D z) + J.T*i.val :=
  let ⟨i,b,_,_,_⟩ := P.pad_peak h
  ⟨i, by rw [(P.pad_radius h).1]; exact b⟩

lemma pad_top (z) : P.stagePad z ≤ P.top := by
  rcases le_or_gt (P.stagePad z) 0 with h | h
  · exact h.trans P.top_pos.le
  obtain ⟨i,a⟩ := P.pad_line h
  apply a.trans
  apply add_le_add _ (P.charge i J.bonus_le)
  exact mul_le_mul_of_nonneg (mul_le_mul_of_nonneg_left (P.bound i) P.Lpos.le)
    (by linarith only [(P.pad_radius h).2.2.1, mul_pos J.fit_last.pos (P.pos i)])
    (mul_nonneg P.Lpos.le (P.pos i).le) (by linarith only [J.Qpos])

end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
