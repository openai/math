module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GUnits
public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelLevel

/-! # Ordinary line labels
Finite coset space for K0 at depth d.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open GLq

variable {q : Nat.Primes} {d e : ℕ}

/-- Labels for ordinary points at depth `d`. -/
def OL (q : Nat.Primes) (d : ℕ) := K q ⧸ (K0 q d).subgroupOf (K q)

namespace OL

instance : One (OL q d) where one := QuotientGroup.mk 1

instance : MulAction (K q) (OL q d) := by unfold OL; infer_instance
instance : MulAction.IsPretransitive (K q) (OL q d) := MulAction.isPretransitive_quotient ..

instance : Finite (OL q d) := by
  have ho : IsOpen (K0 q d : Set (GLq q)) :=
    (K0 q d).isOpen_of_mem_nhds <|
      Filter.mem_of_superset ((isOpen_Kp q d).mem_nhds (Kp q d).one_mem) (Kp_le_K0 q d)
  exact Subgroup.quotient_finite_of_isOpen _ (ho.preimage continuous_subtype_val)

instance : Inhabited (OL q d) := ⟨1⟩

/-- Stabilizer of 1. -/
@[simp]
theorem smul_one_eq_one (g : K q) :
    g • (1 : OL q d) = 1 ↔ (g : GLq q) ∈ K0 q d := by
  change QuotientGroup.mk (g * 1) = _ ↔ _
  erw [mul_one, eq_comm, show (1 : OL q d) = QuotientGroup.mk 1 from rfl,
    QuotientGroup.eq, inv_one, one_mul]
  rfl

/-- Change depth downwards. -/
def reduce (h : d ≤ e) : OL q e → OL q d :=
  Subgroup.quotientMapOfLE <| Subgroup.subgroupOf_mono _ (K0_anti q h)

@[simp] theorem reduce_one (h : d ≤ e) : reduce (q := q) h 1 = 1 := rfl

@[simp] theorem reduce_smul (h : d ≤ e) (g : K q) (x : OL q e) :
    reduce h (g • x) = g • reduce h x :=
  QuotientGroup.induction_on x (fun _ => rfl)

@[simp] theorem reduce_refl (x : OL q d) : reduce le_rfl x = x :=
  QuotientGroup.induction_on x (fun _ => rfl)

theorem reduce_reduce {e' : ℕ} (h : d ≤ e) (k : e ≤ e') (x : OL q e') :
    reduce h (reduce k x) = reduce (h.trans k) x :=
  QuotientGroup.induction_on x (fun _ => rfl)

theorem reduce_surjective (h : d ≤ e) :
    Function.Surjective (reduce (q := q) h) := by
  intro x
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (K q) 1 x
  exact ⟨g • 1, by simp⟩

theorem reduce_bijective (h : d = e) :
    Function.Bijective (reduce (q := q) h.le) := by
  subst e
  rw [show reduce le_rfl = id from funext reduce_refl]
  exact Function.bijective_id

instance : Subsingleton (OL q 0) := by
  have h (x : OL q 0) : x = 1 := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (K q) 1 x
    simp
  exact ⟨fun x y => (h x).trans (h y).symm⟩

end OL

end OAI.NumberTheory.Transcendence.Modularity.LLC

namespace OAI.NumberTheory.Transcendence.Modularity.GLq

variable {q : Nat.Primes} {m : ℕ}

/-- Written to allow rescaling. -/
theorem existsUnique_digit_rel (x y : ℚ_[q]) (h : ‖x‖ ≤ ‖y‖) (hy : y ≠ 0) :
    ∃! i : Fin q, ‖x - i.val * y‖ ≤ ‖y‖ * r q := by
  refine (existsUnique_congr fun i => ?_).mp (exists_fin q (x / y) (by rwa [norm_div, div_le_one (norm_pos_iff.mpr hy)]))
  rw [div_sub' hy, norm_div, div_le_iff₀ (norm_pos_iff.mpr hy), mul_comm y, mul_comm (r q)]

theorem l_digit_mem_K1 (i : ℕ) : l q ((q : ℕ) ^ m * i) ∈ K1 q m := by
  rw [l_mem_K1, norm_mul, norm_pow, norm_q]
  exact mul_le_of_le_one_right (pow_nonneg (r_pos q).le _) (IsUltrametricDist.norm_natCast_le_one ..)

open Matrix

theorem cosets_K0_step {g : GLq q} (hm : m ≠ 0) (hg : g ∈ K0 q m) :
    ∃! i : Fin q, (l q ((q : ℕ) ^ m * i.val))⁻¹ * g ∈ K0 q (m+1) := by
  have hu : ‖(q : ℕ) ^ m * g 0 0‖ = r q ^ m := by
    rw [norm_mul, norm_pow, norm_q, norm_I_00 q g (K0_anti q (Nat.one_le_iff_ne_zero.mpr hm) hg), mul_one]
  rw [mem_K0] at hg
  have hr := existsUnique_digit_rel (g 1 0) ((q : ℕ) ^ m * g 0 0)
    (hu.symm ▸ hg.2) (norm_pos_iff.mp (hu.symm ▸ pow_pos (r_pos q) _))
  rw [hu, ← pow_succ] at hr
  refine (existsUnique_congr (fun i => ?_)).mpr hr
  rw [mem_K0, and_iff_right ((K q).mul_mem ((K q).inv_mem
    (K1_le q m (l_digit_mem_K1 _))) hg.1)]
  rw [← AddChar.map_neg_eq_inv]
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
    G2.val_l, of_apply, cons_val_zero, cons_val_one, one_mul]
  rw [neg_mul, add_comm, ← sub_eq_add_neg,
    mul_comm _ (i.val : ℚ_[q]), mul_assoc]

end OAI.NumberTheory.Transcendence.Modularity.GLq
namespace OAI.NumberTheory.Transcendence.Modularity.LLC.OL

open GLq

variable {q : Nat.Primes} {d e : ℕ}

/-- Lower unipotent final-digit element. -/
def step (d : ℕ) (i : Fin q) : K q :=
  ⟨l q ((q : ℕ) ^ d * i.val), K1_le q d (l_digit_mem_K1 _)⟩

@[simp] theorem coe_step (i : Fin q) :
    (step d i : GLq q) = l q ((q : ℕ) ^ d * i.val) := rfl

theorem step_mem_K1 (i : Fin q) : (step d i : GLq q) ∈ K1 q d :=
  l_digit_mem_K1 _

theorem existsUnique_step (hd : d ≠ 0) (x : OL q (d+1))
    (hx : reduce (Nat.le_succ d) x = 1) :
    ∃! i : Fin q, (step d i)⁻¹ • x = 1 := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (K q) 1 x
  rw [reduce_smul, reduce_one, smul_one_eq_one] at hx
  simp_rw [← mul_smul, smul_one_eq_one]
  exact cosets_K0_step hd hx

/-- Nonidentity label representative. -/
def alt (i : Fin q) : K q := ⟨n q i.val * w q, nw_K ..⟩

@[simp] theorem coe_alt (i : Fin q) : (alt i : GLq q) = n q i.val * w q := rfl

theorem alt_ne (i : Fin q) : alt i • (1 : OL q 1) ≠ 1 :=
  mt (smul_one_eq_one _).mp (nw_not_I q _)

theorem existsUnique_alt (x : OL q 1) (hx : x ≠ 1) :
    ∃! i : Fin q, (alt i)⁻¹ • x = 1 := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (K q) 1 x
  rw [Ne, smul_one_eq_one] at hx
  simp_rw [← mul_smul, smul_one_eq_one]
  exact nw_reps q g.val g.property hx

theorem nontrivial (hd : d ≠ 0) : Nontrivial (OL q d) := by
  have h := Nat.one_le_iff_ne_zero.mpr hd
  let i : Fin q := ⟨0, q.prop.pos⟩
  obtain ⟨x,hx⟩ := reduce_surjective h (alt i • (1 : OL q 1))
  refine ⟨x, 1, fun e => alt_ne i ?_⟩
  rw [← hx, e, reduce_one]

end OAI.NumberTheory.Transcendence.Modularity.LLC.OL
