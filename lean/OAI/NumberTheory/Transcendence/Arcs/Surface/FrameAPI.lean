module

public import OAI.NumberTheory.Transcendence.Arcs.Surface.Realization
public import OAI.NumberTheory.Transcendence.Arcs.Surface.Perturb
public import OAI.NumberTheory.Transcendence.Arcs.Surface.Action

/-!
# Period coordinates

API for a frame and for the realization equations. Linear coordinates (also over ℝ),
integrality/membership tests, change of marking matrices. Construction of frames later.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.Surface

open Curves (πpath)
open Topology Filter Set
open OAI.NumberTheory.Transcendence.SL2 Matrix

variable {B : Profile} {ι : Type} [Fintype ι]

namespace Frame

variable (F : Frame B ι)

lemma read_smul {R : Type*} [DistribSMul R ℂ] (a : R) (v : Period B ℂ) :
    F.read (a • v) = a • F.read v := by
  funext i
  obtain ⟨x,y,hx,hy,p,h⟩ := F.sample i
  rw [h, Period.smul_ev, Pi.smul_apply, h]

lemma symm_read_smul {R : Type*} [DistribSMul R ℂ] (a : R) (u : ι → ℂ) :
    F.read.symm (a • u) = a • F.read.symm u := by
  apply F.read.injective
  rw [Equiv.apply_symm_apply, read_smul, Equiv.apply_symm_apply]

@[simp] lemma read_add (v w) : F.read (v + w) = F.read v + F.read w := by
  funext i
  obtain ⟨x,y,hx,hy,p,h⟩ := F.sample i
  rw [h, Period.add_ev, Pi.add_apply, h,h]

def linear : Period B ℂ ≃ₗ[ℂ] (ι → ℂ) where
  toEquiv := F.read
  map_add' := F.read_add
  map_smul' z v := F.read_smul z v

@[simp] lemma linear_apply (v) : F.linear v = F.read v := rfl
@[simp] lemma symm_linear_apply (u) : F.linear.symm u = F.read.symm u := rfl

attribute [simp] read_smul symm_read_smul

@[simp] lemma read_zero : F.read 0 = 0 := map_zero F.linear

@[simp] lemma read_neg (v) : F.read (-v) = -F.read v := map_neg F.linear v

@[simp] lemma read_sub (v w) :
    F.read (v - w) = F.read v - F.read w := map_sub F.linear v w

@[simp] lemma read_sum {J : Type*} (s : Finset J) (f : J → Period B ℂ) :
    F.read (∑ j ∈ s, f j) = ∑ j ∈ s, F.read (f j) := map_sum F.linear f s

@[simp] lemma symm_read_zero : F.read.symm 0 = 0 := map_zero F.linear.symm

@[simp] lemma symm_read_add (v w) :
    F.read.symm (v + w) = F.read.symm v + F.read.symm w := map_add F.linear.symm v w

@[simp] lemma symm_read_neg (v) : F.read.symm (-v) = -F.read.symm v := map_neg F.linear.symm v

@[simp] lemma symm_read_sub (v w) :
    F.read.symm (v - w) = F.read.symm v - F.read.symm w := map_sub F.linear.symm v w

@[simp] lemma symm_read_sum {J : Type*} (s : Finset J) (f : J → (ι → ℂ)) :
    F.read.symm (∑ j ∈ s, f j) = ∑ j ∈ s, F.read.symm (f j) := map_sum F.linear.symm f s

lemma read_map {H : Type*} [FunLike H ℂ ℂ] [AddMonoidHomClass H ℂ ℂ] (g : H)
    (v : Period B ℂ) :
    F.read (v.map g) = g ∘ F.read v := by
  funext i
  obtain ⟨x,y,hx,hy,p,h⟩ := F.sample i
  rw [h, Period.map_ev, Function.comp_apply, h]

lemma symm_read_comp {H : Type*} [FunLike H ℂ ℂ] [AddMonoidHomClass H ℂ ℂ] (g : H) (u : ι → ℂ) :
    F.read.symm (g ∘ u) = (F.read.symm u).map g := by
  apply F.read.injective
  rw [read_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-! ## Real coefficients -/

def readR (v : Period B ℝ) : ι → ℝ := fun i => (F.read v.ofReal i).re

lemma readR_eq {i x y} {hx : x ∈ B.marks} {hy : y ∈ B.marks}
    {p : πpath x y} (h : ∀ v, F.read v i = v.ev hx hy p)
    (v : Period B ℝ) : F.readR v i = v.ev hx hy p := by
  unfold readR
  rw [h, Period.ofReal_ev, Complex.ofReal_re]

lemma readR_complex (v) : (fun i => (F.readR v i : ℂ)) = F.read v.ofReal := by
  funext i
  obtain ⟨x,y,hx,hy,p,h⟩ := F.sample i
  rw [readR_eq F h, h, Period.ofReal_ev]

/-- Real coordinates. -/
def real : Period B ℝ ≃ₗ[ℝ] (ι → ℝ) where
  toFun := F.readR
  invFun u := (F.read.symm (fun i => (u i : ℂ))).re
  left_inv v := by
    beta_reduce
    rw [readR_complex, Equiv.symm_apply_apply]
    ext; simp
  right_inv u := by
    funext i
    obtain ⟨x,y,hx,hy,p,h⟩ := F.sample i
    rw [readR_eq F h, Period.re_ev, ← h, Equiv.apply_symm_apply, Complex.ofReal_re]
  map_add' v w := by
    funext i
    obtain ⟨x,y,hx,hy,p,h⟩ := F.sample i
    rw [Pi.add_apply, readR_eq F h, readR_eq F h, readR_eq F h, Period.add_ev]
  map_smul' r v := by
    funext i
    obtain ⟨x,y,hx,hy,p,h⟩ := F.sample i
    rw [Pi.smul_apply, readR_eq F h, readR_eq F h, Period.smul_ev, RingHom.id_apply]

lemma real_eq {i x y} {hx : x ∈ B.marks} {hy : y ∈ B.marks}
    {p : πpath x y} (h : ∀ v, F.read v i = v.ev hx hy p)
    (v : Period B ℝ) : F.real v i = v.ev hx hy p := readR_eq F h v

@[simp] lemma read_ofReal (v : Period B ℝ) :
    F.read v.ofReal = fun i => (F.real v i : ℂ) := (F.readR_complex v).symm

@[simp] lemma read_complex (v w : Period B ℝ) :
    F.read (v.complex w) = fun i => F.real v i + Complex.I * F.real w i := by
  simp [Period.complex]; rfl

@[simp] lemma real_re (v : Period B ℂ) : F.real v.re = fun i => (F.read v i).re := by
  funext i
  obtain ⟨x,y,hx,hy,p,h⟩ := F.sample i
  rw [real_eq F h, h, Period.re_ev]

@[simp] lemma real_im (v : Period B ℂ) : F.real v.im = fun i => (F.read v i).im := by
  funext i
  obtain ⟨x,y,hx,hy,p,h⟩ := F.sample i
  rw [real_eq F h, h, Period.im_ev]

@[simp] lemma symm_read_ofReal (u : ι → ℝ) :
    F.read.symm (fun i => (u i : ℂ)) = (F.real.symm u).ofReal := by
  apply F.read.injective; simp

lemma symm_read_re (u : ι → ℂ) :
    (F.read.symm u).re = F.real.symm (fun i => (u i).re) := by
  apply F.real.injective; simp

lemma symm_read_im (u : ι → ℂ) :
    (F.read.symm u).im = F.real.symm (fun i => (u i).im) := by
  apply F.real.injective; simp

lemma expand_real {x y} (hx : x ∈ B.marks) (hy : y ∈ B.marks) (p : πpath x y) :
    ∃ a : ι → ℤ, ∀ v : Period B ℝ, v.ev hx hy p = ∑ i, (a i : ℝ) * F.real v i := by
  obtain ⟨a,h⟩ := F.expand hx hy p
  refine ⟨a,fun v => Complex.ofReal_injective ?_⟩
  simpa using h v.ofReal

/-! ## Lattice -/

end Frame

/-- All evaluations belong. -/
def Period.MapsInto {A : Type*} [AddCommGroup A] (v : Period B A) (s : Set A) : Prop :=
  ∀ ⦃x y⦄ (hx : x ∈ B.marks) (hy : y ∈ B.marks) (p : πpath x y), v.ev hx hy p ∈ s

lemma Period.MapsInto.move {A : Type*} [AddCommGroup A] {v : Period B A}
    {s : Set A} (h : v.MapsInto s) (e : Remark B) :
    (e.move v).MapsInto s :=
  fun _ _ hx hy p => h (e⁻¹.marks hx) (e⁻¹.marks hy) (e⁻¹.path p)

/-- Integer-valued periods. -/
abbrev Period.Integral {A : Type*} [AddCommGroupWithOne A] (v : Period B A) :=
  v.MapsInto ↑(Int.castAddHom A).range

namespace Frame

variable (F : Frame B ι)

lemma mapsInto_iff (S : AddSubgroup ℂ) (v : Period B ℂ) :
    v.MapsInto ↑S ↔ ∀ i, F.read v i ∈ S := by
  constructor
  · intro h i
    obtain ⟨x,y,hx,hy,p,hp⟩ := F.sample i
    rw [hp]
    exact h hx hy p
  · intro h x y hx hy p
    obtain ⟨a,ha⟩ := F.expand hx hy p
    rw [ha]
    exact S.sum_mem fun i _ => by rw [← zsmul_eq_mul]; exact zsmul_mem (h i) _

lemma integral_iff (v : Period B ℂ) :
    v.Integral ↔ ∀ i, ∃ m : ℤ, m = F.read v i := F.mapsInto_iff _ v

lemma mapsInto_real_iff (S : AddSubgroup ℝ) (v : Period B ℝ) :
    v.MapsInto ↑S ↔ ∀ i, F.real v i ∈ S := by
  constructor
  · intro h i
    obtain ⟨x,y,hx,hy,p,hp⟩ := F.sample i
    rw [real_eq F hp]
    exact h hx hy p
  · intro h x y hx hy p
    obtain ⟨a,ha⟩ := F.expand_real hx hy p
    rw [ha]
    exact S.sum_mem fun i _ => by rw [← zsmul_eq_mul]; exact zsmul_mem (h i) _

lemma integral_real_iff (v : Period B ℝ) :
    v.Integral ↔ ∀ i, ∃ m : ℤ, m = F.real v i := F.mapsInto_real_iff _ v

variable [DecidableEq ι]

lemma integral_symm_read_single (i : ι) :
    (F.read.symm (Pi.single i 1)).Integral := by
  rw [F.integral_iff]
  intro j
  exact ⟨(Pi.single i 1 : ι → ℤ) j, by simp [Pi.single_apply]⟩

lemma integral_symm_real_single (i : ι) :
    (F.real.symm (Pi.single i 1)).Integral := by
  rw [F.integral_real_iff]
  intro j
  exact ⟨(Pi.single i 1 : ι → ℤ) j, by simp [Pi.single_apply]⟩

/-! ## Change-of-marking matrices -/

variable {κ : Type} [Fintype κ]

/-- Columns express transported coordinate vectors. -/
def matrix (H : Frame B κ) (e : Remark B) : Matrix κ ι ℂ :=
  LinearMap.toMatrix'
    (F.linear.symm.trans ((e.linear ℂ).trans H.linear)).toLinearMap

lemma matrix_mulVec (H : Frame B κ) (e : Remark B) (u : ι → ℂ) :
    F.matrix H e *ᵥ u = H.read (e.move (F.read.symm u)) :=
  LinearMap.toMatrix'_mulVec _ _

lemma matrix_integral (H : Frame B κ) (e : Remark B) (i j) :
    ∃ n : ℤ, n = F.matrix H e i j := by
  change ∃ n : ℤ, n = ((F.matrix H e).col j i : ℂ)
  rw [← mulVec_single_one,matrix_mulVec]
  exact (H.integral_iff _).mp ((F.integral_symm_read_single j).move e) i

lemma matrix_mul {μ : Type} [Fintype μ] (K : Frame B μ) [DecidableEq κ] (H : Frame B κ)
    (e f : Remark B) : F.matrix K (e*f) = H.matrix K e * F.matrix H f := by
  apply Matrix.ext_of_mulVec_single
  intro
  rw [← mulVec_mulVec, matrix_mulVec,matrix_mulVec,matrix_mulVec,Remark.mul_move,
    Equiv.symm_apply_apply]

@[simp] lemma matrix_one : F.matrix F 1 = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro
  rw [one_mulVec,matrix_mulVec,Remark.one_move,Equiv.apply_symm_apply]

def ρ : Remark B →* Matrix ι ι ℂ where
  toFun := F.matrix F
  map_one' := F.matrix_one
  map_mul' := F.matrix_mul F F

variable (e : Remark B)

lemma ρ_integral (i j) : ∃ n : ℤ, n = F.ρ e i j := F.matrix_integral F e i j

lemma ρ_mulVec (u : ι → ℂ) :
    F.ρ e *ᵥ u = F.read (e.move (F.read.symm u)) :=
  F.matrix_mulVec F e u

lemma ρ_read (v : Period B ℂ) :
    F.ρ e *ᵥ F.read v = F.read (e.move v) := by rw [ρ_mulVec,Equiv.symm_apply_apply]

lemma ρ_ker : F.ρ e = 1 ↔ e.Neutral := by
  rw [Remark.neutral_iff]
  constructor
  · intro h v
    apply F.read.injective
    rw [← ρ_read,h,one_mulVec]
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro
    rw [one_mulVec,ρ_mulVec,h,Equiv.apply_symm_apply]

end Frame

namespace Remark

lemma move_eq_iff {A : Type*} [AddCommGroup A] (e : Remark B) (v w : Period B A) :
    e.move v = w ↔
    ∀ ⦃x y⦄ (hx : x ∈ B.marks) (hy : y ∈ B.marks) (p : πpath x y),
      w.ev (e.marks hx) (e.marks hy) (e.path p) = v.ev hx hy p := by
  constructor
  · rintro rfl x y hx hy p
    exact e.move_ev_path v hx hy p
  · intro h
    have : e⁻¹.move w = v := by
      ext x y hx hy p
      show w.ev ((e⁻¹)⁻¹.marks hx) ((e⁻¹)⁻¹.marks hy) ((e⁻¹)⁻¹.path p) = _
      rw [inv_inv,h hx hy p]
    rw [← this,← mul_move,mul_inv_cancel,one_move]

end Remark

/-! ## Realization equations -/

namespace Realization

variable {C : T.Cone} (R : Realization B C) (α β : Raw B) (e : Remark B)

@[simp] lemma q_sl (g : G) : R.q (g • α) = g • R.q α := by
  obtain ⟨γ,h,h'⟩ := R.SL α g
  exact (congrArg R.q (Raw.ext (Cocycle.ext fun p => (h' p).symm))).trans h

@[simp] lemma q_radius (r : Radius) : R.q (r • α) = r • R.q α := by
  obtain ⟨γ,h,h'⟩ := R.radius α r
  exact (congrArg R.q (Raw.ext (Cocycle.ext fun p => (h' p).symm))).trans h

lemma smul_q_eq_iff (γ : C.Γ) :
    γ • R.q α = R.q β ↔ ∃ e, R.act e = γ ∧ e • α = β := by
  simp only [R.remark,Remark.sends_iff]

@[simp] lemma q_remark : R.q (e • α) = R.act e • R.q α :=
  ((R.smul_q_eq_iff ..).mpr ⟨e,rfl,rfl⟩).symm

lemma q_eq_iff : R.q α = R.q β ↔ ∃ e : Remark B, e.Neutral ∧ e • α = β := by
  simpa only [one_smul,R.ker] using R.smul_q_eq_iff α β 1

lemma rho_read (v : Period B ℂ) :
    C.ρ (R.act e) *ᵥ R.frame.read v = R.frame.read (e.move v) := by
  rw [← Equiv.symm_apply_eq]
  exact ((e.move_eq_iff ..).mpr (R.rho e v)).symm

lemma rho_act : C.ρ (R.act e) = R.frame.ρ e := by
  apply Matrix.ext_of_mulVec_single
  intro
  rw [Frame.ρ_mulVec,← R.rho_read,Equiv.apply_symm_apply]

include R in
lemma rho_integral (γ : C.Γ) (i j) : ∃ n : ℤ, n = C.ρ γ i j := by
  obtain ⟨e,rfl⟩ := R.act_surjective γ
  rw [rho_act]
  exact R.frame.ρ_integral e i j

include R in
lemma rho_injective : Function.Injective C.ρ := by
  suffices ∀ γ, C.ρ γ = 1 → γ = 1 by
    intro x y h
    apply mul_inv_eq_one.mp
    apply this
    rw [map_mul,h,← map_mul,mul_inv_cancel,map_one]
  intro γ
  obtain ⟨e,rfl⟩ := R.act_surjective γ
  rw [rho_act,R.ker,Frame.ρ_ker]
  exact id

lemma N_eq_agy [Geometry] (v : Period B ℂ) :
    C.N (R.q α) (R.frame.read v) = α.agy v :=
  (R.AGY α v).unique (α.isLUB_agy v)

lemma eventually_iff {P : C.X → Prop} :
    (∀ᶠ x in 𝓝 (R.q α), P x) ↔ ∃ ε > 0, ∀ β, α.Close β ε → P (R.q β) := by
  rw [(R.topology α).eventually_iff]
  simp

end Realization

end OAI.NumberTheory.Transcendence.Arcs.Surface
