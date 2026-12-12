module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDefs
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive flags in matrix language

Our projected flags in coordinates and the associated operators and Hodge metric.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open H VHS Matrix Filter
open scoped ComplexOrder

/-- Comparison of energy along rays. -/
def RayControl : Prop :=
  ∀ {r n : Type} [DecidableEq r] [Fintype r] [DecidableEq n] [Fintype n]
    (B : Pairing n) (N : r → Mat n) (F : Filtration n),
    let ray (y : r → ℝ) := push (shift N (fun i => Complex.I * y i)) F
    B.Logs N → (∀ i, Lowers (N i) F) →
    (∃ c : ℝ, ∀ y : r → ℝ, (∀ i, c < y i) → B.Positive (ray y)) →
    ∀ u v : r → ℝ, (∀ i, 0 < u i) → (∀ i, 0 < v i) →
    ∀ x : n → ℂ, (fun t : ℝ => star x ⬝ᵥ B.H (ray (t • u)) *ᵥ x)
      =O[atTop] (fun t : ℝ => star x ⬝ᵥ B.H (ray (t • v)) *ᵥ x)

variable {n : Type} [DecidableEq n] [Fintype n]
  {F : Filtration n} {p q : ℤ} {x y : n → ℂ}
  {g h : Mat n}

@[simp] lemma push_one (F : Filtration n) : push 1 F = F := by
  funext p
  simp [push]

omit [DecidableEq n] in
lemma push_mul (g h : Mat n) (F : Filtration n) : push (g * h) F = push g (push h F) := by
  funext p
  simp [push, Submodule.map_comp]

lemma mat_inv_mul (hg : IsUnit g) : g⁻¹ * g = 1 :=
  nonsing_inv_mul g ((g.isUnit_iff_isUnit_det).mp hg)

lemma mat_mul_inv (hg : IsUnit g) : g * g⁻¹ = 1 :=
  mul_nonsing_inv g ((g.isUnit_iff_isUnit_det).mp hg)

lemma mat_inv_unit (hg : IsUnit g) : IsUnit g⁻¹ :=
  .of_mul_eq_one _ (mat_inv_mul hg)

lemma mat_surj (hg : IsUnit g) : Function.Surjective g.mulVec :=
  letI := hg.invertible
  mulVec_surjective_of_invertible _

omit [DecidableEq n] in
lemma mulVec_mem_push (g : Mat n) (hx : x ∈ F p) :
    g *ᵥ x ∈ push g F p := ⟨_, hx, rfl⟩

lemma mulVec_mem_push_iff (hg : IsUnit g) :
    g *ᵥ x ∈ push g F p ↔ x ∈ F p :=
  ⟨fun ⟨_, hy, he⟩ => mulVec_injective_of_isUnit hg he ▸ hy, mulVec_mem_push g⟩

lemma mem_push_iff (hg : IsUnit g) :
    x ∈ push g F p ↔ g⁻¹ *ᵥ x ∈ F p := by
  rw [← mulVec_mem_push_iff hg (x := g⁻¹ *ᵥ x), mulVec_mulVec, mat_mul_inv hg, one_mulVec]

namespace Projects
variable {R : Mat n} {S : Submodule ℂ (n → ℂ)}

omit [DecidableEq n] in
lemma mem_iff (h : Projects R S) : x ∈ S ↔ R *ᵥ x = x :=
  ⟨h.fix _, fun e => e ▸ h.mem _⟩

omit [DecidableEq n] in
lemma idem (h : Projects R S) : R * R = R :=
  Matrix.mulVec_injective <| funext fun x => by rw [← mulVec_mulVec, h.fix _ (h.mem x)]

omit [DecidableEq n] in
lemma range (h : Projects R S) : LinearMap.range R.mulVecLin = S := by
  ext x
  exact ⟨by rintro ⟨y,rfl⟩; exact h.mem _, fun hx => ⟨x,h.fix _ hx⟩⟩

lemma map (h : Projects R S) (hg : IsUnit g) :
    Projects (g * R * g⁻¹) (S.map g.mulVecLin) where
  mem x := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact ⟨_, h.mem _, rfl⟩
  fix x hx := by
    obtain ⟨y,hy,rfl⟩ := hx
    change _ *ᵥ g *ᵥ y = _
    rw [mulVec_mulVec, mul_assoc, mat_inv_mul hg, mul_one, ← mulVec_mulVec, h.fix _ hy]
    rfl

end Projects

lemma ProjectsFil.push {R : ℤ → Mat n} (hr : ProjectsFil R F) (hg : IsUnit g) :
    ProjectsFil (fun p => g * R p * g⁻¹) (push g F) :=
  fun p => (hr p).map hg

omit [DecidableEq n] in
lemma adjoint_dot (g : Mat n) (x y : n → ℂ) :
    star (g *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ gᴴ *ᵥ y := by
  rw [star_mulVec, dotProduct_mulVec]

omit [DecidableEq n] in
lemma ext_dot (he : ∀ x y, star x ⬝ᵥ g *ᵥ y = star x ⬝ᵥ h *ᵥ y) : g = h := by
  classical
  apply Matrix.mulVec_injective
  ext y i
  simpa using he (star (Pi.single i 1)) y

namespace Pairing

variable {B : Pairing n}

lemma Isom.isUnit (hg : B.Isom g) : IsUnit g :=
  isUnit_of_mul_isUnit_right (hg.symm ▸ B.isUnit : IsUnit (gᴴ * B.Q * g))

lemma Isom.dot (hg : B.Isom g) (x y : n → ℂ) :
    star (g *ᵥ x) ⬝ᵥ B.Q *ᵥ g *ᵥ y = star x ⬝ᵥ B.Q *ᵥ y := by
  rw [adjoint_dot, mulVec_mulVec, mulVec_mulVec, hg]

lemma isom_iff : B.Isom g ↔
    ∀ x y, star (g *ᵥ x) ⬝ᵥ B.Q *ᵥ g *ᵥ y = star x ⬝ᵥ B.Q *ᵥ y :=
  ⟨Isom.dot, fun h => ext_dot fun x y => by
    rw [← h, adjoint_dot, mulVec_mulVec, mulVec_mulVec]⟩

lemma isom_one (B : Pairing n) : B.Isom 1 := by simp [Isom]

lemma Isom.mul (hg : B.Isom g) (hh : B.Isom h) : B.Isom (g * h) := by
  apply isom_iff.2
  intro x y
  rw [← mulVec_mulVec, ← mulVec_mulVec, hg.dot, hh.dot]

lemma Isom.inv (hg : B.Isom g) : B.Isom g⁻¹ := by
  apply isom_iff.2
  intro x y
  rw [← hg.dot]
  simp only [mulVec_mulVec, mat_mul_inv hg.isUnit, one_mulVec]

lemma Isom.pow (hg : B.Isom g) (k : ℕ) : B.Isom (g ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact B.isom_one
  | succ k ih => rw [pow_succ]; exact ih.mul hg

lemma Positive.push (hf : B.Positive F) (hg : B.Isom g) :
    B.Positive (push g F) where
  anti _ _ hp := Submodule.map_mono (hf.anti hp)
  top := by
    ext x
    rw [mem_push_iff hg.isUnit, hf.top]
    simp
  bot := by simp [Spec.push, hf.bot]
  pos p v hv hn ho := by
    obtain ⟨w,rfl⟩ := mat_surj hg.isUnit v
    rw [model_h, hg.dot]
    apply hf.pos p w ((mulVec_mem_push_iff hg.isUnit).mp hv) (by rintro rfl; simp at hn)
    introv hw
    rw [model_h, ← hg.dot]
    exact ho _ (mulVec_mem_push _ hw)

namespace Positive

variable (hf : B.Positive F)

def flag : Flag B.model := ⟨F,hf⟩

lemma P_mulVec (p : ℤ) (x : n → ℂ) : B.P F p *ᵥ x = hf.flag.P p x := by
  rw [P, dite_eq_left hf, LinearMap.toMatrix'_mulVec]
  rfl

lemma gr_mulVec (p : ℤ) (x : n → ℂ) : B.gr F p *ᵥ x = hf.flag.Q p x := by
  rw [gr, sub_mulVec, hf.P_mulVec, hf.P_mulVec]; rfl

include hf

lemma proj (p : ℤ) : Projects (B.P F p) (F p) where
  mem x := by rw [hf.P_mulVec]; exact hf.flag.P_mem _ _
  fix x hx := by rw [hf.P_mulVec]; exact hf.flag.P_eq hx

lemma P_self (p : ℤ) : (B.P F p)ᴴ * B.Q = B.Q * B.P F p := by
  apply ext_dot
  intro x y
  rw [← mulVec_mulVec, ← adjoint_dot, ← mulVec_mulVec,
    hf.P_mulVec, hf.P_mulVec]
  exact hf.flag.P_symm ..

lemma dot_P (hx : x ∈ F p) (y) :
    star x ⬝ᵥ B.Q *ᵥ B.P F p *ᵥ y = star x ⬝ᵥ B.Q *ᵥ y := by
  rw [hf.P_mulVec]
  exact hf.flag.h_P _ hx

lemma eq_P_iff : y = B.P F p *ᵥ x ↔ y ∈ F p ∧
    ∀ z ∈ F p, star z ⬝ᵥ B.Q *ᵥ y = star z ⬝ᵥ B.Q *ᵥ x :=
  ⟨fun he => he.symm ▸ ⟨(hf.proj p).mem _, fun _ hz => hf.dot_P hz _⟩,
   fun ⟨hy,he⟩ => hf.flag.eq_of_h hy ((hf.proj p).mem _) fun z hz =>
     (he z hz).trans (hf.dot_P hz _).symm⟩

lemma P_grade (hx : x ∈ hf.flag.grade p) (q : ℤ) :
    B.P F q *ᵥ x = if q ≤ p then x else 0 := by
  split_ifs with h
  · exact (hf.proj q).fix _ (hf.anti h hx.1)
  symm
  refine hf.eq_P_iff.mpr ⟨zero_mem _, fun z hz => ?_⟩
  rw [mulVec_zero, dotProduct_zero]
  exact (hx.2 _ (hf.anti (show p+1 ≤ q by omega) hz)).symm

lemma gr_grade (hx : x ∈ hf.flag.grade p) (q : ℤ) :
    B.gr F q *ᵥ x = if q = p then x else 0 := by
  rw [gr, sub_mulVec, hf.P_grade hx, hf.P_grade hx]
  split_ifs <;> first | omega | simp

lemma proj_gr (p : ℤ) : Projects (B.gr F p) (hf.flag.grade p) where
  mem x := by rw [hf.gr_mulVec]; exact hf.flag.Q_mem _ _
  fix x hx := by rw [hf.gr_grade hx, ite_eq_left rfl]

lemma gr_self (p : ℤ) : (B.gr F p)ᴴ * B.Q = B.Q * B.gr F p := by
  rw [gr, conjTranspose_sub, mul_sub, sub_mul, hf.P_self, hf.P_self]

lemma gr_outside (hp : p ∉ B.steps) : B.gr F p = 0 := by
  apply Matrix.mulVec_injective
  funext x
  rw [hf.gr_mulVec, hf.flag.Q_outside hp, zero_mulVec]
  rfl

lemma sum_gr : ∑ p ∈ B.steps, B.gr F p = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [sum_mulVec, one_mulVec]
  simp_rw [hf.gr_mulVec]
  exact hf.flag.sum_Q x

lemma ext_gr_right (he : ∀ p ∈ B.steps, g * B.gr F p = h * B.gr F p) : g = h := by
  rw [← mul_one g, ← mul_one h, ← hf.sum_gr, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl he

lemma P_mul_gr (p q : ℤ) :
    B.P F p * B.gr F q = if p ≤ q then B.gr F q else 0 := by
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec, hf.P_grade ((hf.proj_gr q).mem _)]
  split <;> simp

lemma gr_mul (p q : ℤ) :
    B.gr F p * B.gr F q = if p = q then B.gr F q else 0 := by
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec, hf.gr_grade ((hf.proj_gr q).mem _)]
  split <;> simp

lemma P_sum (p : ℤ) :
    B.P F p = ∑ q ∈ B.steps, if p ≤ q then B.gr F q else 0 := by
  rw [← mul_one (B.P F p), ← hf.sum_gr, Finset.mul_sum]
  simp_rw [hf.P_mul_gr]

lemma sum_mul_gr (c : ℤ → ℂ) (q : ℤ) :
    (∑ p ∈ B.steps, c p • B.gr F p) * B.gr F q = c q • B.gr F q := by
  rw [Finset.sum_mul]
  simp_rw [smul_mul_assoc, hf.gr_mul, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [hf.gr_outside h, smul_zero]

lemma A_mul_gr (p : ℤ) : B.A F * B.gr F p = (-2 * Complex.I * p) • B.gr F p :=
  hf.sum_mul_gr (fun _ => _) _

lemma C_mul_gr (p : ℤ) : B.C F * B.gr F p = ((-1 : ℂ) ^ p) • B.gr F p :=
  hf.sum_mul_gr (fun _ => _) _

lemma C_sq : B.C F * B.C F = 1 := by
  apply hf.ext_gr_right
  intro p hp
  rw [mul_assoc, hf.C_mul_gr, one_mul, mul_smul_comm, hf.C_mul_gr,
    smul_smul, ← mul_zpow]
  simp

lemma C_self : (B.C F)ᴴ * B.Q = B.Q * B.C F := by
  rw [C, conjTranspose_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, hf.gr_self]
  simp

lemma A_skew : B.Skew (B.A F) := by
  rw [Skew, A, conjTranspose_sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro p hp
  rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, hf.gr_self,
    ← add_smul]
  simp

lemma C_isom : B.Isom (B.C F) := by
  rw [Isom, hf.C_self, mul_assoc, hf.C_sq, mul_one]

lemma H_herm : (B.H F).IsHermitian := by
  rw [H, IsHermitian, conjTranspose_mul, B.herm.eq, hf.C_self]

lemma H_gr (p : ℤ) : (B.gr F p)ᴴ * B.H F = B.H F * B.gr F p := by
  rw [H, ← mul_assoc, hf.gr_self, mul_assoc, mul_assoc, hf.C_mul_gr]
  congr 1
  apply hf.ext_gr_right
  intro q hq
  rw [mul_assoc, hf.C_mul_gr, mul_smul_comm, smul_mul_assoc, hf.gr_mul]
  split <;> simp_all

lemma H_mass (x : n → ℂ) :
    (star x ⬝ᵥ B.H F *ᵥ x).re = ∑ p ∈ B.steps, hf.flag.mass p x := by
  rw [H, C, Finset.mul_sum, sum_mulVec, dotProduct_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [mul_smul_comm, smul_mulVec, dotProduct_smul,
    ← mulVec_mulVec, hf.gr_mulVec, Flag.mass, model_h]
  have : (-1 : ℂ) ^ p = sg p := by simp [sg]
  rw [this, smul_eq_mul, Complex.re_ofReal_mul]

lemma posDef : (B.H F).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hf.H_herm, fun x hx => Complex.pos_iff.mpr ⟨?_,?_⟩⟩
  · rw [hf.H_mass]
    apply Finset.sum_pos' (fun p _ => hf.flag.mass_nonneg ..)
    by_contra! hn
    apply hx
    rw [← hf.flag.sum_Q x]
    exact Finset.sum_eq_zero fun p hp => not_not.mp fun h => (hf.flag.mass_pos h).not_ge (hn p hp)
  · symm
    apply Complex.conj_eq_iff_im.mp
    change star _ = _
    conv_lhs => rw [Matrix.star_dotProduct, star_star, adjoint_dot, hf.H_herm.eq]

lemma H_det : ‖(B.H F).det‖ = ‖B.Q.det‖ := by
  rw [H, det_mul, norm_mul]
  have : ‖(B.C F).det‖ * ‖(B.C F).det‖ = 1 := by
    rw [← norm_mul, ← det_mul, hf.C_sq, det_one, norm_one]
  rw [show ‖(B.C F).det‖ = 1 by nlinarith [norm_nonneg (B.C F).det], mul_one]

lemma P_push (hg : B.Isom g) (p : ℤ) :
    B.P (Spec.push g F) p * g = g * B.P F p := by
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  symm
  apply (hf.push hg).eq_P_iff.mpr
  refine ⟨mulVec_mem_push _ ((hf.proj p).mem _), ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change star (g *ᵥ z) ⬝ᵥ _ = star (g *ᵥ z) ⬝ᵥ _
  rw [hg.dot, hg.dot, hf.dot_P hz]

lemma gr_push (hg : B.Isom g) (p : ℤ) :
    B.gr (Spec.push g F) p * g = g * B.gr F p := by
  rw [gr, gr, sub_mul, hf.P_push hg, hf.P_push hg, mul_sub]

lemma A_push (hg : B.Isom g) :
    B.A (Spec.push g F) * g = g * B.A F := by
  rw [A, A, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [smul_mul_assoc, mul_smul_comm, hf.gr_push hg]

lemma C_push (hg : B.Isom g) :
    B.C (Spec.push g F) * g = g * B.C F := by
  rw [C, C, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [smul_mul_assoc, mul_smul_comm, hf.gr_push hg]

lemma H_push (hg : B.Isom g) :
    gᴴ * B.H (Spec.push g F) * g = B.H F := by
  rw [H, H, ← mul_assoc, mul_assoc, hf.C_push hg, ← mul_assoc, hg]

end Positive

namespace Pure

variable (hf : B.Pure F)
include hf

lemma decomp (p : ℤ) (x : n → ℂ) :
    ∃ y ∈ F p, ∃ z, star z ∈ F (1-p) ∧ y + z = x :=
  Submodule.mem_sup.mp ((hf.compl p).sup_eq_top.symm ▸ Submodule.mem_top : x ∈ _)

lemma orth' (hx : star x ∈ F (1-p)) (hy : y ∈ F p) :
    B.model.h x y = 0 :=
  hf.iso _ _ _ hx (by simpa)

lemma orth (hx : star x ∈ F (1-p)) : x ∈ (F p).orthogonalBilin B.model.h :=
  fun _ hy => B.model.symm.eq_iff.mp (hf.orth' hx hy)

lemma orth_iff :
    x ∈ (F p).orthogonalBilin B.model.h ↔ star x ∈ F (1-p) := by
  refine ⟨?_, hf.orth⟩
  intro hx
  obtain ⟨y,hy,z,hz,rfl⟩ := hf.decomp p x
  have hy' : y ∈ (F p).orthogonalBilin B.model.h := by
    simpa using sub_mem hx (hf.orth hz)
  have : y = 0 := B.model.nondeg _ fun w => by
    obtain ⟨u,hu,v,hv,rfl⟩ := hf.decomp p w
    rw [map_add, LinearMap.add_apply, hf.orth' hv hy, hy' _ hu, add_zero]
  rwa [this, zero_add]

lemma positive : B.Positive F where
  anti := hf.anti
  top := hf.top
  bot := hf.bot
  pos p v hv hn ho := hf.pos _ _ hn hv (by rw [show -p = 1-(p+1) by omega]; exact hf.orth_iff.mp ho)

lemma grade_iff :
    x ∈ hf.positive.flag.grade p ↔ x ∈ F p ∧ star x ∈ F (-p) := by
  rw [Flag.grade, Submodule.mem_inf]
  change x ∈ F p ∧ x ∈ (F _).orthogonalBilin _ ↔ _
  rw [hf.orth_iff, show 1-(p+1) = -p by omega]

lemma gr_zero_fix (hx : x ∈ F 0) (hx' : star x ∈ F 0) :
    B.gr F 0 *ᵥ x = x :=
  (hf.positive.proj_gr _).fix _ (hf.grade_iff.mpr ⟨hx, by simpa⟩)

lemma A_zero (hx : x ∈ F 0) (hx' : star x ∈ F 0) :
    B.A F *ᵥ x = 0 := by
  rw [← hf.gr_zero_fix hx hx', mulVec_mulVec, hf.positive.A_mul_gr]
  simp

lemma H_zero (hx : x ∈ F 0) (hx' : star x ∈ F 0) :
    B.H F *ᵥ x = B.Q *ᵥ x := by
  rw [← hf.gr_zero_fix hx hx', mulVec_mulVec, H, mul_assoc, hf.positive.C_mul_gr,
    zpow_zero, one_smul, ← mulVec_mulVec]

end Pure

end Pairing

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
