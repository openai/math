module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Spray
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Slash

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open UpperHalfPlane hiding I
open OAI.NumberTheory.Transcendence.MixedTate.Modular ModularForm SlashAction
open scoped MatrixGroups ComplexConjugate

/-! Fricke relations. -/
open Matrix Complex
open scoped Real Manifold


def pivot (C : ℚ) (p : ℕ) : G := gl !![0, -(p:ℚ)⁻¹; C*p, 0]

variable {C : ℚ} {p : ℕ}

lemma val_pivot (c : 0 < C) (h : 0 < p) :
    (pivot C p).val = !![0, -(p:ℚ)⁻¹; C*p, 0] :=
  gl_val (by simp [h.ne',c.ne'])

lemma pos_pivot (c : 0 < C) (h : 0 < p) :
    0 < (pivot C p).det.val := by simp [val_pivot c h]; positivity

def hookK (C : ℚ) (μ : ℂ) := -I * μ / √(C:ℝ)

namespace Shunt
variable {E : Echo} {μ : ℂ}

lemma hook (s : Shunt E C μ) (c : 0 < C) :
    E.spray ∣[(1:ℤ)] pivot C 1 = hookK C μ • E.bar.spray := by
  have d := pos_pivot c one_pos
  refine nozzle_ext (E.holo.slash _ _) (E.bar.holo.const_smul _) (fun y hy ↦ ?_)
  rw [rat_slash_apply d,sub_self,zpow_zero,mul_one,_root_.zpow_neg,zpow_one,
    Pi.smul_apply,smul_eq_mul]
  have den : denom (toReal (pivot C 1)) (nozzle y) = C * (y*I) := by
    rw [denom_toReal,val_pivot c one_pos,nozzle_val hy]
    simp
  have c' : 0 < (C:ℝ) := by positivity
  have cn : (C:ℂ) ≠ 0 := by exact_mod_cast c.ne'
  have yn : (y:ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have eq : toReal (pivot C 1) • nozzle y = nozzle (1/(C*y)) := by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos (toReal_pos d),den,num_toReal,val_pivot c one_pos,
      nozzle_val hy,nozzle_val (by positivity)]
    simp
    field_simp
    simp
  rw [eq,s.invert c _ hy,den,hookK]
  have rt : (√(C:ℝ) : ℂ)^2 = (C:ℂ) := by exact_mod_cast Real.sq_sqrt c'.le
  have rn : (√(C:ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  field_simp
  rw [rt,I_sq]; ring

lemma twirl (c : 0 < C) (h : 0 < p)
    (s : Shunt E (C*p^2) μ) :
    E.spray ∣[(1:ℤ)] pivot C p = hookK C μ • E.bar.spray := by
  have cp : 0 < C*p^2 := by positivity
  have pn : (p:ℚ) ≠ 0 := by positivity
  have q : (p:ℚ)⁻¹ ≠ 0 := inv_ne_zero pn
  rw [show pivot C p = pivot (C*p^2) 1 * Zmat (p:ℚ)⁻¹ by
      apply Units.ext
      rw [Units.val_mul,val_pivot c h,val_pivot cp one_pos,val_Z q,mul_fin_two]
      apply congr_two <;> simp
      field_simp,
    slash_mul,slash_Z q,s.hook cp,smul_smul,
    show (1:ℤ)-2 = -1 from rfl,_root_.zpow_neg_one, Rat.cast_inv, Rat.cast_natCast, inv_inv]
  congr 1
  rw [hookK,hookK,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),
    ofReal_mul,ofReal_natCast,← div_div,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h.ne')]

lemma resize (s : Shunt E C μ) (c : 0 < C) (h : 0 < p)
    (i j : ℕ) (ij : i*j = p^2) :
    (E.spray ∣[(1:ℤ)] Vmat i) ∣[(1:ℤ)] pivot C p =
      ((p:ℂ) / i * hookK C μ) • E.bar.spray ∣[(1:ℤ)] Vmat j := by
  obtain ⟨a,b⟩ : 0 < i ∧ 0 < j := by
    have : i*j ≠ 0 := by rw [ij]; positivity
    exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul this),Nat.pos_of_ne_zero (right_ne_zero_of_mul this)⟩
  have prod : (i:ℚ)*j = (p:ℚ)^2 := by exact_mod_cast ij
  have nz : (p:ℚ) ≠ 0 := by positivity
  have q : (i:ℚ)/p ≠ 0 := by positivity
  rw [← slash_mul,
    show Vmat i * pivot C p = pivot C 1 * Vmat j * Zmat ((i:ℚ)/p) by
      apply Units.ext
      rw [Units.val_mul,val_V a,val_pivot c h,mul_fin_two,
        Units.val_mul,val_Z q,Units.val_mul,val_V b,val_pivot c one_pos,mul_fin_two,mul_fin_two]
      apply congr_two <;> simp [div_eq_mul_inv]
      field_simp
      rw [← prod]; ring,
    slash_mul,slash_Z q,slash_mul,s.hook c,rat_smul_slash (pos_V b),smul_smul,
    show (1:ℤ)-2 = -1 from rfl,_root_.zpow_neg_one,Rat.cast_div,
    Rat.cast_natCast,Rat.cast_natCast,inv_div]

end Shunt

lemma V_one : Vmat 1 = 1 := by
  apply Units.ext; rw [val_V one_pos,Units.val_one,one_fin_two]; norm_num

lemma pivotal (c : 0 < C) (h : 0 < p) (γ : SL(2,ℤ)) (y : ℤ)
    (bot : γ 1 1 = p) (left : (γ 1 0 : ℚ) = C * y) :
    Umat (γ 0 1 / (p:ℚ)) * pivot C p =
      qsl γ * pivot C 1 * Umat (y/(p:ℚ)) := by
  have d := γ.prop
  rw [det_fin_two,bot] at d
  have t : (γ 0 0 : ℚ) * p - γ 0 1 * (C*y) = 1 := by rw [← left]; exact_mod_cast d
  have pn : (p:ℚ) ≠ 0 := by positivity
  apply Units.ext
  rw [Units.val_mul,val_U,val_pivot c h,mul_fin_two,Units.val_mul,
    Units.val_mul,val_U,val_qsl,val_pivot c one_pos,mul_fin_two,mul_fin_two,bot,left]
  apply congr_two <;> simp <;> field_simp
  · linear_combination t
  · ring

lemma slash_sub (f g : ℍ → ℂ) (A : G) :
    (f-g) ∣[(1:ℤ)] A = f ∣[(1:ℤ)] A - g ∣[(1:ℤ)] A := by
  rw [sub_eq_add_neg,sub_eq_add_neg,add_slash,neg_slash]

lemma gap_formula (c : 0 < C) (h : 0 < p) (γ : SL(2,ℤ)) (y : ℤ) (bot : γ 1 1 = p)
    (left : (γ 1 0 : ℚ) = C * y) (f : ℍ → ℂ) (z : ℂ) :
    (f ∣[(1:ℤ)] Umat (γ 0 1 / (p:ℚ))) ∣[(1:ℤ)] pivot C p -
      z • (f ∣[(1:ℤ)] pivot C 1) ∣[(1:ℤ)] Umat (y/(p:ℚ)) =
    ((f ∣[(1:ℤ)] γ - z • f) ∣[(1:ℤ)] pivot C 1) ∣[(1:ℤ)] Umat (y/(p:ℚ)) := by
  rw [← slash_mul,pivotal c h γ y bot left,slash_mul,slash_mul,slash_qsl,
    slash_sub,slash_sub,rat_smul_slash (pos_pivot c one_pos),rat_smul_slash (pos_U _)]

lemma trans_same (f : ℍ → ℂ) (m : ℚ) (period : ∀ k : ℤ, f ∣[(1:ℤ)] Umat (k*m) = f)
    (h : 0 < p) (a b : ℤ) (e : (a : ZMod p) = b) :
    f ∣[(1:ℤ)] Umat (a*m/p) = f ∣[(1:ℤ)] Umat (b*m/p) := by
  obtain ⟨k,t⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) p).mp
    (by rw [Int.cast_sub,e,sub_self])
  rw [show a*m/p = k*m + b*m/p by
    have u : (a:ℚ) = p*k+b := by exact_mod_cast sub_eq_iff_eq_add.mp t
    rw [u]; field_simp, U_add,slash_mul,period]

lemma sumUnits [Fact p.Prime] {M : Type*} [AddCommMonoid M] (f : ZMod p → M) :
    ∑ i, f i = (∑ i : (ZMod p)ˣ, f i) + f 0 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0)]
  congr 1
  symm
  refine Finset.sum_bij (fun i _ ↦ i.val)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨i.ne_zero,Finset.mem_univ _⟩)
    (fun _ _ _ _ ↦ Units.ext) (fun x hx ↦
      ⟨Units.mk0 x (Finset.mem_erase.mp hx).1,Finset.mem_univ _,rfl⟩) (fun _ _ ↦ rfl)

lemma vanish_step (f : ℍ → ℂ) (m : ℚ) (period : ∀ k : ℤ, f ∣[(1:ℤ)] Umat (k*m) = f)
    [Fact p.Prime] (z : (∑ i : (ZMod p)ˣ, f ∣[(1:ℤ)] Umat ((i : ZMod p).val * m / p)) = 0) :
    f = 0 := by
  let t (i : ZMod p) := Umat (i.val*m/p)
  have s : (∑ i, f ∣[(1:ℤ)] t i) = f := by
    rw [sumUnits]
    unfold t
    rw [z,ZMod.val_zero,Nat.cast_zero,zero_mul,zero_div,U_zero,slash_one,zero_add]
  have eq (j : ZMod p) : f ∣[(1:ℤ)] t j = f := by
    conv_lhs => rw [← s,sum_slash]
    refine Eq.trans (Fintype.sum_equiv (Equiv.addRight j) _ _ (fun i ↦ ?_)) s
    rw [← slash_mul]; unfold t
    rw [← U_add,← add_div,← add_mul]
    simpa using trans_same f m period (NeZero.pos p)
      ((i.val : ℤ) + j.val) (i+j).val (by simp)
  change ∑ i : (ZMod p)ˣ, f ∣[(1:ℤ)] t i = 0 at z
  simp_rw [eq] at z
  rw [Finset.sum_const,Finset.card_univ,smul_eq_zero] at z
  exact z.resolve_left (NeZero.ne _)
