module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle.Deck
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing.Taper
import OAI.NumberTheory.Langlands.Witt.Laurent.Carry

/-!
# Scalar spindle on a collar
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands FF Witt Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle

open Pricing

/-- A rational center slope. -/
structure Aim where
  s : ℝ
  pos : 0 < s
  rat : Sweep.RatDepth s

def Aim.apron (a : Aim) (w : Apron) : Deck :=
  let h := w.bounds a.pos
  ⟨w.lo a.s, w.hi a.s, h.1, h.2.1.trans h.2.2⟩

lemma Aim.center (a : Aim) (w) : a.s ∈ a.apron w := (w.bounds a.pos).2

abbrev Aim.collar (a : Aim) (t : Taper) := a.apron t.toApron

variable {p : ℕ} [Fact p.Prime] (n : ℕ) (t : Taper) (a : Aim) (v : ℝ) (c : Shade)

/-- Contour for depth of raw digits. -/
def tension (j : ℤ) := a.s * t.shape n c j + v

lemma tension_fin (j : Fin n) : v ≤ tension n t a v c j := by
  unfold tension
  push_cast
  exact le_add_of_nonneg_left (mul_nonneg a.pos.le (t.shape_fin n c j).1)

lemma tension_mono : Antitone (tension n t a v c) := by
  intro i j h
  unfold tension
  gcongr
  · exact a.pos.le
  exact (t.strictAnti n c).antitone (by exact_mod_cast h)

lemma tension_rational {v} (h : Sweep.RatDepth v) (j) :
    Sweep.RatDepth (tension n t a v c j) :=
  (a.rat.mul (t.rational _ _ (show Sweep.RatDepth (j:ℝ) from ⟨j, by simp⟩))).add h

def Fine (x : Raw p) : Prop :=
  ∀ j, ‖x.digit j‖ ≤ pRad p (tension n t a v c j)

variable {n t a v c} {x y : Raw p}

namespace Fine

lemma earlier (h : Fine n t a v c x) (j) (i) (g : i ≤ j) :
    ‖x.digit i‖ ≤ pRad p (tension n t a v c j) :=
  (h _).trans (pRad_le_pRad.mpr (tension_mono _ _ _ _ _ g))

lemma zero : Fine n t a v c (0 : Raw p) := by intro j; simpa using pRad_nonneg p _

lemma add (h : Fine n t a v c x) (k : Fine n t a v c y) : Fine n t a v c (x + y) := by
  intro j
  rw [Bounded.digit, map_add]
  exact Laurent.digit_add_le' (h.earlier j) (k.earlier j)

lemma neg (h : Fine n t a v c x) : Fine n t a v c (-x) := by
  intro j
  rw [Bounded.digit, map_neg]
  exact Laurent.digit_neg_le' (h.earlier j)

lemma shade (h : Fine n t a v c x) {b} (g : b ≤ c) : Fine n t a v b x := by
  intro j
  refine (h j).trans (pRad_le_pRad.mpr ?_)
  unfold tension
  gcongr
  · exact a.pos.le
  exact t.mono _ _ g

lemma shift (h : Fine n t a v c x) (q : ℚ) : Fine n t a (v + q) c (orb p 0 q * x) := by
  intro j
  rw [digit_orb_zero_mul, norm_mul, Tilt.norm_scale, tension, ←add_assoc, pRad_add, mul_comm]
  exact mul_le_mul_of_nonneg_right (h _) (pRad_nonneg ..)

lemma orb_mem (i) (q : ℚ) (h : tension n t a v c i ≤ q) :
    Fine n t a v c (orb p i q) := by
  intro j
  rw [digit_orb]
  split
  · subst j; rw [Tilt.norm_scale]; exact pRad_le_pRad.mpr h
  · simpa using pRad_nonneg p _

variable [Theory] [WittData]

/-- Integral actors preserve the spindle: test positive shifts at left of collar,
negative shifts at right. -/
lemma mul (hx : ‖load (a.collar t) x‖ ≤ 1) (hy : Fine n t a v c y) :
    Fine n t a v c (x * y) := by
  intro k
  rw [Bounded.digit, map_mul]
  apply Laurent.digit_mul_le'
  intro i j g
  rw [norm_mul, Bounded.digit_toLaurent, Bounded.digit_toLaurent]
  refine le_trans ?_ (pRad_le_pRad.mpr (tension_mono _ _ _ _ _ g))
  obtain ⟨s, hs, e⟩ : ∃ s ∈ a.collar t, tension n t a v c (i + j) ≤
      s * (0 - i) + tension n t a v c j := by
    unfold tension
    push_cast
    rcases le_total 0 (i:ℝ) with r | r
    · refine ⟨t.lo a.s, (a.collar t).left, ?_⟩
      have d := (t.drop_scaled n a.pos.le (show (j:ℝ) ≤ i + j by linarith) c).1
      linarith
    · refine ⟨t.hi a.s, (a.collar t).right, ?_⟩
      have d := (t.drop_scaled n a.pos.le (show (i:ℝ) + j ≤ j by linarith) c).2
      linarith
  rw [←pRad_zero p, bath_norm] at hx
  refine le_trans ?_ (pRad_le_pRad.mpr e)
  rw [pRad_add]
  exact mul_le_mul ((gauss_load hs x 0).mp (hx s hs) i) (hy j) (norm_nonneg _) (pRad_nonneg ..)

lemma bound (hx : Fine n t a v c x) :
    B.gauss a.s⁻¹ (load (a.collar t) x) ≤ pRad p (n + v / a.s - t.D) := by
  rw [gauss_load (a.center _)]
  intro i
  refine (hx i).trans (pRad_le_pRad.mpr ?_)
  unfold tension
  have h := mul_le_mul_of_nonneg_left (abs_le.mp (t.error n c i)).1 a.pos.le
  linarith [div_mul_cancel₀ v a.pos.ne']

lemma of_small (hx : B.gauss a.s⁻¹ (load (a.collar t) x) ≤ pRad p (n + v / a.s + t.D)) :
    Fine n t a v c x := by
  rw [gauss_load (a.center _)] at hx
  intro i
  refine (hx i).trans (pRad_le_pRad.mpr ?_)
  unfold tension
  have h := mul_le_mul_of_nonneg_left (abs_le.mp (t.error n c i)).2 a.pos.le
  linarith [div_mul_cancel₀ v a.pos.ne']

end Fine

variable [Theory] [WittData] (n t a v c)

scoped instance ccsBath (d : Deck) : ContinuousConstSMul (AinfC p) (Bath p d) where
  continuous_const_smul _ := by simp only [Algebra.smul_def]; fun_prop

variable (p) in
def cordSeed : Submodule (AinfC p) (Bath p (a.collar t)) where
  carrier := {z | ∃ x, Fine n t a v c x ∧ load _ x = z}
  zero_mem' := ⟨_, Fine.zero, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x, h, rfl⟩ ⟨y, k, rfl⟩
    exact ⟨_, h.add k, map_add ..⟩
  smul_mem' := by
    rintro z _ ⟨x, h, rfl⟩
    refine ⟨algebraMap _ _ z * x, Fine.mul ?_ h, ?_⟩
    · rw [AlgHom.commutes]
      exact norm_cast_le _ _
    · rw [map_mul, AlgHom.commutes, Algebra.smul_def]

variable (p) in
def cord : Submodule (AinfC p) (Bath p (a.collar t)) :=
  (cordSeed p n t a v c).topologicalClosure

variable {n t a v c} {z : Bath p (a.collar t)}

omit [Theory] [WittData] in
lemma via_dense {X Y : Type} [TopologicalSpace Y] {f : X → Y}
    (d : DenseRange f) {U V : Set Y} (hu : IsOpen U) (hv : IsClosed V)
    (h : ∀ x, f x ∈ U → f x ∈ V) : U ⊆ V := by
  intro y hy
  by_contra e
  obtain ⟨x, hx, ne⟩ := d.exists_mem_open (hu.inter hv.isOpen_compl) ⟨y, hy, e⟩
  exact ne (h x hx)

lemma cord.closed : IsClosed (cord p n t a v c : Set (Bath p (a.collar t))) := isClosed_closure

lemma cord.ind {P : Bath p (a.collar t) → Prop} (hz : z ∈ cord p n t a v c)
    (k : IsClosed {z | P z}) (h : ∀ x, Fine n t a v c x → P (load _ x)) : P z :=
  closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact h _ hx) k hz

lemma load_mem_cord : load (a.collar t) x ∈ cord p n t a v c ↔ Fine n t a v c x := by
  constructor
  · intro h
    change _ ∈ closure (cordSeed p n t a v c : Set (Bath p (a.collar t))) at h
    obtain ⟨_, hy, y, f, rfl⟩ := mem_closure_iff.mp h _
      Metric.isOpen_ball (Metric.mem_ball_self (pRad_pos p (n + v / a.s + t.D)))
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, ←map_sub] at hy
    have k := (B.gauss_le_norm _ ((a.collar t).reg (a.center _))).trans hy.le
    simpa using (Fine.of_small k).add f
  · intro h
    exact subset_closure (s:= (cordSeed p n t a v c : Set (Bath p (a.collar t)))) ⟨x, h, rfl⟩

lemma cord.bound (hz : z ∈ cord p n t a v c) :
    B.gauss a.s⁻¹ z ≤ pRad p (n + v / a.s - t.D) :=
  cord.ind hz (isClosed_le (B.continuous_gauss _) continuous_const) (fun _ h => h.bound)

lemma cord.small (h : B.gauss a.s⁻¹ z ≤ pRad p (n + v / a.s + t.D)) :
    z ∈ cord p n t a v c := by
  let F := fun x => B.gauss a.s⁻¹ (x - z)
  have g : Continuous F := (B.continuous_gauss _).comp (continuous_id.sub continuous_const)
  refine via_dense (dense_load p _) (isOpen_lt g (continuous_const (y:=pRad p (n + v / a.s + t.D))))
    cord.closed ?_ (show F z < _ by simpa [F] using pRad_pos p _)
  intro x k
  apply load_mem_cord.mpr
  apply Fine.of_small
  simpa [F] using (B.gauss_add _ _ _).trans (max_le (show F (load _ x) < _ from k).le h)

lemma cord.tiny (h : ‖z‖ ≤ pRad p (n + v / a.s + t.D)) : z ∈ cord p n t a v c :=
  cord.small ((B.gauss_le_norm _ ((a.collar t).reg (a.center _))).trans h)

lemma cord.isOpen : IsOpen (cord p n t a v c : Set (Bath p (a.collar t))) := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  refine ⟨_, pRad_pos p (n + v / a.s + t.D), fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  simpa using (cord p n t a v c).add_mem (cord.tiny hy.le) hx

lemma cord.shade {b} (h : b ≤ c) : cord p n t a v c ≤ cord p n t a v b :=
  fun _ hz => cord.ind hz cord.closed (fun _ f => load_mem_cord.mpr (f.shade h))

lemma cord.mul {w : Bath p (a.collar t)} (h : ‖w‖ ≤ 1) (hz : z ∈ cord p n t a v c) :
    w * z ∈ cord p n t a v c := by
  refine cord.ind (z:=z) hz (cord.closed.preimage (continuous_const.mul continuous_id)) ?_
  intro x f
  rw [←dist_zero_right] at h
  refine via_dense (dense_load p _) (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero)
    (cord.closed.preimage (continuous_id.mul continuous_const)) ?_ h
  intro y k
  rw [Metric.mem_closedBall, dist_zero_right] at k
  change load _ y * load _ x ∈ cord _ _ _ _ _ _
  rw [←map_mul]
  exact load_mem_cord.mpr (f.mul k)

lemma cord.shift (hz : z ∈ cord p n t a v c) (q : ℚ) :
    load _ (orb p 0 q) * z ∈ cord p n t a (v + q) c := by
  refine cord.ind (z:=z) hz (cord.closed.preimage (continuous_const.mul continuous_id)) ?_
  intro x f
  simp only [Pi.mul_apply,id_eq]
  rw [←map_mul]
  exact load_mem_cord.mpr (f.shift q)

lemma cord.dampen {b} {w : Bath p (a.collar t)} (h : ‖w‖ ≤ pRad p (2 * t.D))
    (hz : z ∈ cord p n t a v c) : w * z ∈ cord p n t a v b := by
  apply cord.small
  apply (B.gauss_mul_le _ _ _).trans
  refine (mul_le_mul ((B.gauss_le_norm _ ((a.collar t).reg (a.center _))).trans h)
    (cord.bound hz) (B.gauss_nonneg ..) (pRad_nonneg ..)).trans ?_
  rw [←pRad_add, pRad_le_pRad]
  linarith

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle
