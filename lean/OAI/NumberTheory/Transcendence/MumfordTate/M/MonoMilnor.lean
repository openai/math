module

public import OAI.NumberTheory.Transcendence.Lefschetz.Antipode
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoBubble
import OAI.NumberTheory.Transcendence.Geo.Betti.Point

/-! # The local Morse model

Relative cohomology of the complex ball modulo a Milnor fiber
(a positive real level of the quadratic), and the antipode
coming from rotation by half of the angle in the base.

We compare directly to the real local orientation module by
pullback by "real part": on the fiber this map is a homotopy
equivalence to the punctured real vector space.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Milnor

open Set Metric Topology unitInterval
open Betti

variable {d : ℕ}

abbrev Space (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev RealForm (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Quadratic polynomial. -/
def quad (z : Space d) : ℂ := ∑ i, (z i)^2

lemma quad_smul (a : ℂ) (z : Space d) : quad (a • z) = a^2 * quad z := by
  simp [quad, mul_pow, Finset.mul_sum]

lemma quad_real_smul (a : ℝ) (z : Space d) : quad (a • z) = (a:ℂ)^2 * quad z :=
  quad_smul (a:ℂ) z

@[simp] lemma quad_zero : quad (0 : Space d) = 0 := by simp [quad]
@[simp] lemma quad_neg (z : Space d) : quad (-z) = quad z := by simp [quad]

def re (z : Space d) : RealForm d := WithLp.toLp 2 (fun i => (z i).re)
def im (z : Space d) : RealForm d := WithLp.toLp 2 (fun i => (z i).im)
def combine (x : RealForm d × RealForm d) : Space d :=
  WithLp.toLp 2 (fun i => ⟨x.1 i, x.2 i⟩)

@[simp] lemma re_combine (x : RealForm d × RealForm d) : re (combine x) = x.1 := rfl
@[simp] lemma im_combine (x : RealForm d × RealForm d) : im (combine x) = x.2 := rfl
@[simp] lemma combine_re_im (z : Space d) : combine (re z, im z) = z := rfl
@[simp] lemma re_neg (z : Space d) : re (-z) = -re z := rfl

@[fun_prop] lemma continuous_re : Continuous (re (d := d)) := by unfold re; fun_prop
@[fun_prop] lemma continuous_im : Continuous (im (d := d)) := by unfold im; fun_prop
@[fun_prop] lemma continuous_combine : Continuous (combine (d := d)) := by
  unfold combine
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

lemma norm_sq (z : Space d) : ‖z‖^2 = ‖re z‖^2 + ‖im z‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [re, im, Complex.sq_norm, Complex.normSq_apply, Finset.sum_add_distrib, ← sq]

lemma quad_re (z : Space d) : (quad z).re = ‖re z‖^2 - ‖im z‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [quad, re, im, Finset.sum_sub_distrib, sq]

lemma quad_im_scale (a b : ℝ) (z : Space d) :
    (quad (combine (a • re z, b • im z))).im = a * b * (quad z).im := by
  rw [quad, quad, Complex.im_sum, Complex.im_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    simp [combine, re, im, sq]
    ring)

lemma norm_sq_of_quad {z : Space d} {ε : ℝ} (hz : quad z = ε) :
    ‖re z‖^2 = ε + ‖im z‖^2 := by
  rw [← sub_eq_iff_eq_add, ← quad_re, hz, Complex.ofReal_re]

abbrev Ball (d : ℕ) (r : ℝ) := ball (0 : Space d) r

def level (d : ℕ) (r ε : ℝ) : Set (Ball d r) := {z | quad z.1 = ε}

variable {r ε : ℝ}

def projection (d : ℕ) (r : ℝ) : C(Ball d r, RealForm d) :=
  ⟨fun z => re z.1, continuous_re.comp continuous_subtype_val⟩

lemma maps_projection (hε : 0 < ε) :
    MapsTo (projection d r) (level d r ε) {0}ᶜ := by
  intro z hz he
  have := norm_sq_of_quad hz
  rw [show re z.1 = 0 from he, norm_zero] at this
  linarith [sq_nonneg ‖im z.1‖]

private abbrev Punct (d : ℕ) := ↥({0}ᶜ : Set (RealForm d))

private def stretch (e : ℝ) (x : Punct d) : RealForm d :=
  (Real.sqrt e / ‖x.1‖) • x.1

private lemma continuous_stretch :
    Continuous (fun p : ℝ × Punct d => stretch p.1 p.2) := by
  unfold stretch
  fun_prop (disch := exact fun x => norm_ne_zero_iff.mpr x.2.2)

private lemma norm_stretch (x : Punct d) :
    ‖stretch ε x‖ = Real.sqrt ε := by
  have hn : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
  rw [stretch, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn]

/-- Real sphere inclusion after normalizing to length √ε. -/
private def back (d : ℕ) (hε : 0 < ε) (hr : Real.sqrt ε < r) :
    C(Punct d, level d r ε) where
  toFun x := ⟨⟨combine (stretch ε x, 0), by
    rw [Ball, mem_ball, dist_zero_right]
    apply lt_of_eq_of_lt _ hr
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp [norm_sq, norm_stretch]⟩, by
      change quad (combine _) = _
      apply Complex.ext
      · simp [quad_re, norm_stretch, Real.sq_sqrt hε.le]
      · simp [combine, quad, sq]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_combine.comp
      ((continuous_stretch.comp (continuous_const.prodMk continuous_id)).prodMk
        continuous_const)

private abbrev proj (d : ℕ) (r : ℝ) (hε : 0 < ε) : C(level d r ε, Punct d) :=
  subMap (projection d r) (maps_projection hε)

private lemma homotopic_left (d : ℕ) (hε : 0 < ε) (hr : Real.sqrt ε < r) :
    ((back d hε hr).comp (proj d r hε)).Homotopic (.id _) := by
  let y (p : I × level d r ε) := p.1.1 • im p.2.1.1
  have cy : Continuous y := by unfold y; fun_prop
  let x (p : I × level d r ε) := stretch (ε + ‖y p‖^2) (proj d r hε p.2)
  have cx : Continuous x :=
    continuous_stretch.comp ((continuous_const.add (cy.norm.pow 2)).prodMk
      ((proj d r hε).continuous.comp continuous_snd))
  let z p := combine (x p, y p)
  have xn p : ‖x p‖^2 = ε + ‖y p‖^2 := by
    unfold x
    rw [norm_stretch, Real.sq_sqrt (by positivity)]
  have hz p : z p ∈ Ball d r := by
    have hp : ‖p.2.1.1‖ < r := mem_ball_zero_iff.mp p.2.1.2
    apply mem_ball_zero_iff.mpr
    unfold z
    refine lt_of_le_of_lt ((sq_le_sq₀ (by positivity) (by positivity)).mp ?_) hp
    rw [norm_sq, norm_sq p.2.1.1, re_combine, im_combine, xn, norm_sq_of_quad p.2.2]
    have : ‖y p‖^2 ≤ ‖im p.2.1.1‖^2 :=
      pow_le_pow_left₀ (by positivity) (by
        unfold y
        rw [norm_smul, Real.norm_of_nonneg p.1.2.1]
        exact mul_le_of_le_one_left (by positivity) p.1.2.2) _
    gcongr
  have q p : quad (z p) = ε := by
    apply Complex.ext
    · simp [quad_re, z, xn]
    · let a := Real.sqrt (ε + ‖y p‖^2) / ‖(proj d r hε p.2).1‖
      refine (quad_im_scale a p.1.1 p.2.1.1).trans ?_
      rw [show quad p.2.1.1 = ε from p.2.2, Complex.ofReal_im, mul_zero]
  refine ⟨{
    toFun := fun p => ⟨⟨z p,hz p⟩, q p⟩
    continuous_toFun := ((continuous_combine.comp (cx.prodMk cy)).subtype_mk hz).subtype_mk _
    map_zero_left := fun w => Subtype.ext (Subtype.ext ?_)
    map_one_left := fun w => Subtype.ext (Subtype.ext ?_)
  }⟩
  · change z (0, w) = combine (stretch ε (proj d r hε w), 0)
    simp [z, x, y]
  · change z (1, w) = w.1.1
    have hn : ‖re w.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr (proj d r hε w).2
    simp [z, x, y, stretch, proj, projection, ← norm_sq_of_quad w.2, div_self hn]

private lemma homotopic_right (d : ℕ) (hε : 0 < ε) (hr : Real.sqrt ε < r) :
    ((proj d r hε).comp (back d hε hr)).Homotopic (.id _) := by
  let a (p : I × Punct d) := (1-p.1.1) * (Real.sqrt ε / ‖p.2.1‖) + p.1.1
  have hn (p : I × Punct d) : 0 < ‖p.2.1‖ := norm_pos_iff.mpr p.2.2
  have ha p : 0 < a p := by
    have := hn p
    have h0 := p.1.2.1
    rcases lt_or_eq_of_le p.1.2.2 with h|h
    · have := sub_pos.mpr h
      unfold a
      positivity
    · simp [a,h]
  have ca : Continuous a := by
    unfold a
    fun_prop (disch := exact fun p => (hn p).ne')
  refine ⟨{
    toFun := fun p => ⟨a p • p.2.1, smul_ne_zero (ha p).ne' p.2.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun x => Subtype.ext ?_
    map_one_left := fun x => Subtype.ext ?_
  }⟩
  · change a (0, x) • x.1 = stretch ε x
    simp [a,stretch]
  · simp [a]

def antipode (d : ℕ) (r : ℝ) : C(Ball d r, Ball d r) :=
  ⟨fun z => ⟨-z.1, mem_ball_zero_iff.mpr (by rw [norm_neg]; exact mem_ball_zero_iff.mp z.2)⟩,
    by fun_prop⟩

lemma maps_antipode : MapsTo (antipode d r) (level d r ε) (level d r ε) :=
  fun z hz => (quad_neg z.1).trans hz

lemma contractible_ball (d : ℕ) (hr : 0 < r) :
    ContractibleSpace (Ball d r) :=
  (convex_ball _ _).contractibleSpace (nonempty_ball.mpr hr)

variable (R : Type) [Ring R]

lemma level_orientation (d : ℕ) (hε : 0 < ε) (hr : Real.sqrt ε < r) :
    OrientationLike R d (level d r ε) (antipode d r) := by
  have p := orientationLike_vector (V := RealForm d) R (n := d)
    (by simp [RealForm])
  have := contractible_ball d (lt_trans (by positivity) hr)
  exact p.pull _ maps_antipode (projection d r) (maps_projection hε) rfl
    (subPull_bijective R _ _ (pull_qiso_contractible _)
      (pull_qiso_homotopy (back d hε hr) (homotopic_left d hε hr)
        (homotopic_right d hε hr)))

/-! ### Rotation -/

def phase : C(I, ℂ) :=
  ⟨fun t => Complex.exp ((t:ℝ) * Real.pi * Complex.I), by fun_prop⟩

@[simp] lemma phase_zero : phase 0 = 1 := by simp [phase]
@[simp] lemma phase_one : phase 1 = -1 := by simp [phase]
@[simp] lemma norm_phase (t) : ‖phase t‖ = 1 := by
  simp [phase, Complex.norm_exp]

def spin (ε : ℝ) (t : I) : ℂ := phase t ^ 2 * ε

@[simp] lemma spin_zero : spin ε 0 = ε := by simp [spin]
@[simp] lemma spin_one : spin ε 1 = ε := by simp [spin]
lemma norm_spin (hε : 0 < ε) (t : I) : ‖spin ε t‖ = ε := by
  simp [spin, abs_of_pos hε]

@[fun_prop] lemma continuous_spin {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {g : X → I} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => spin (f x) (g x)) := by unfold spin; fun_prop

def rotate (d : ℕ) (r : ℝ) : C(I × Ball d r, Ball d r) :=
  ⟨fun p => ⟨phase p.1 • p.2.1, mem_ball_zero_iff.mpr (by
    rw [norm_smul, norm_phase, one_mul]
    exact mem_ball_zero_iff.mp p.2.2)⟩, by fun_prop⟩

@[simp] lemma rotate_zero (z) : rotate d r (0,z) = z :=
  Subtype.ext (by simp [rotate])
@[simp] lemma rotate_one (z) : rotate d r (1,z) = antipode d r z :=
  Subtype.ext (by simp [rotate,antipode])

lemma quad_rotate {z : Ball d r} (hz : z ∈ level d r ε) (t : I) :
    quad (rotate d r (t,z)).1 = spin ε t :=
  (quad_smul _ _).trans (congrArg _ hz)

/-! ### Small circles and conjugacy -/

variable {E : Type} [TopologicalSpace E] {good : Set (E × ℂ)}

def offset (x : E × ℂ) (w : ℂ) : E × ℂ := (x.1, x.2 + w)

@[fun_prop] lemma continuous_offset {X : Type*} [TopologicalSpace X]
    {f : X → E × ℂ} {g : X → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => offset (f x) (g x)) := by unfold offset; fun_prop

structure Meridian (good : Set (E × ℂ)) (x : E × ℂ) (ε : ℝ) : Prop where
  pos : 0 < ε
  mem (w : ℂ) : w ≠ 0 → ‖w‖ ≤ ε → offset x w ∈ good

namespace Meridian

variable {x y : E × ℂ} {δ : ℝ}
    (m : Meridian good x ε)

include m
omit [TopologicalSpace E] in
lemma spin_mem (t : I) : offset x (spin ε t) ∈ good :=
  m.mem _ (norm_pos_iff.mp ((norm_spin m.pos t).symm ▸ m.pos)) (norm_spin m.pos t).le

omit [TopologicalSpace E] in
lemma shrink (hδ : 0 < δ) (h : δ ≤ ε) : Meridian good x δ :=
  ⟨hδ, fun _ ne le => m.mem _ ne (le.trans h)⟩

def base : good := ⟨offset x ε, by simpa using m.spin_mem 0⟩

def circle : Path m.base m.base where
  toFun t := ⟨_,m.spin_mem t⟩
  source' := by simp [base]
  target' := by simp [base]

open Path.Homotopic.Quotient Curves

def loop : πpath m.base m.base := .mk m.circle

def Conjugate (n : Meridian good y δ) : Prop :=
  ∃ p : πpath m.base n.base, p.trans n.loop = m.loop.trans p

variable (n : Meridian good y δ)

lemma conjugate_of_link (p : Path x y) (q : Path ε δ)
    (h : ∀ t, Meridian good (p t) (q t)) :
    m.Conjugate n := by
  let r : Path m.base n.base := {
    toFun t := (h t).base
    source' := Subtype.ext (by simp [base])
    target' := Subtype.ext (by simp [base])
    continuous_toFun := by unfold base; fun_prop
  }
  let F : C(I × I, good) := ⟨fun t => (h t.1).circle t.2, by
    change Continuous (fun t => (⟨offset _ (spin _ _),_⟩ : good))
    fun_prop⟩
  refine ⟨.mk r, path_square m.circle n.circle r r F ?_ ?_ ?_ ?_⟩
  · intro t
    apply Subtype.ext
    change offset (p 0) (spin (q 0) t) = offset x (spin ε t)
    rw [p.source, q.source]
  · intro t
    apply Subtype.ext
    change offset (p 1) (spin (q 1) t) = offset y (spin δ t)
    rw [p.target, q.target]
  · exact fun t => (h t).circle.source
  · exact fun t => (h t).circle.target

variable {m n}

lemma Conjugate.trans {z : E × ℂ} {a : ℝ} {o : Meridian good z a}
    (hm : m.Conjugate n) (hn : n.Conjugate o) : m.Conjugate o := by
  obtain ⟨p,hp⟩ := hm
  obtain ⟨q,hq⟩ := hn
  exact ⟨p.trans q, by rw [trans_assoc,hq,← trans_assoc,hp,trans_assoc]⟩

variable (m n)

lemma concentric (n' : Meridian good x δ) : m.Conjugate n' := by
  have w : Meridian good x (max ε δ) := by rcases max_choice ε δ with e|e <;> rwa [e]
  obtain ⟨q, hq⟩ := ((convex_Ioc 0 (max ε δ)).isPathConnected ⟨_, w.pos, le_rfl⟩).joinedIn
    ε ⟨m.pos, le_max_left _ _⟩ δ ⟨n'.pos, le_max_right _ _⟩
  exact conjugate_of_link m n' (.refl x) q fun t => w.shrink (hq t).1 (hq t).2

lemma conjugate (p : Path x y) (r : ℝ) (hr : 0 < r)
    (h : ∀ t (w : ℂ), w ≠ 0 → ‖w‖ < r → offset (p t) w ∈ good) :
    m.Conjugate n := by
  have mp (t) : Meridian good (p t) (r/2) :=
    ⟨by positivity, fun _ ne le => h t _ ne (le.trans_lt (half_lt_self hr))⟩
  have m₀ : Meridian good x (r/2) := by simpa using mp 0
  have m₁ : Meridian good y (r/2) := by simpa using mp 1
  exact (m.concentric m₀).trans ((m₀.conjugate_of_link m₁ p (.refl _) mp).trans (m₁.concentric n))

end Meridian

end OAI.NumberTheory.Transcendence.MumfordTate.M.Milnor
