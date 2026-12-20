module

public import OAI.NumberTheory.RankCircuits.XL.North.Current
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Label
import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Rotor

open Nat (Primes)
open Auto North

variable (q : Primes)

/-- (Reduction of) the root controlling inertia. -/
def a : kL q := small q (via q (zeta (q.val^2-1)))

def b : kL q := a q ^ q.val

lemma a_prim : IsPrimitiveRoot (a q) (q.val^2-1) :=
  primitive_small_zeta (tame_degree q (by decide))

lemma a_ne : a q ≠ 0 := (a_prim q).ne_zero (level_ne_zero (tame_degree q (by decide)))

lemma b_ne : b q ≠ 0 := pow_ne_zero _ (a_ne q)

lemma b_pow : b q ^ q.val = a q := by
  have h := q.2.one_lt
  have sq : 1 ≤ q.val^2 := Nat.one_le_pow _ _ h.le
  rw [b, ← pow_mul, ← pow_two, ← Nat.sub_add_cancel sq, pow_succ, (a_prim q).pow_eq_one, one_mul]

lemma ratio_prim : IsPrimitiveRoot (b q / a q) (q.val+1) := by
  rw [show b q / a q = a q ^ (q.val-1) by rw [b, pow_sub₀ _ (a_ne q) q.2.one_lt.le, pow_one, div_eq_mul_inv]]
  exact (a_prim q).pow (Nat.pos_of_ne_zero (level_ne_zero (tame_degree q (by decide))))
    (by simpa [mul_comm] using Nat.sq_sub_sq q.val 1)

lemma different : b q ≠ a q := by
  rw [Ne, ← div_eq_one_iff_eq (a_ne q)]
  exact (ratio_prim q).ne_one (Nat.succ_lt_succ q.2.pos)

/-- Feed integral coordinates directly into residue arithmetic. -/
def read : ℤ_[q] →+* kL q := (algebraMap (ZMod q.val) (kL q)).comp PadicInt.toZMod

lemma read_eq (x) :
    read q x = algebraMap (ZMod q.val) (kL q) (PadicInt.toZMod x) := rfl

lemma read_pow (x : ℤ_[q]) : read q x ^ q.val = read q x := by
  rw [read_eq, ← map_pow, ZMod.pow_card]

lemma read_eq_read {x y : ℤ_[q]} : read q x = read q y ↔
    PadicInt.toZMod x = PadicInt.toZMod y :=
  (algebraMap (ZMod q.val) (kL q)).injective.eq_iff

lemma read_zero (x) : read q x = 0 ↔ residue q 1 x = 0 := by
  rw [← map_zero (read q), read_eq_read, map_zero, residue_eq_zero_iff, pow_one, toZMod_eq_zero]

lemma trace_lift : ∃ x, read q x = a q + b q := by
  have e : (a q + b q) ^ q.val = a q + b q := by
    rw [add_pow_char,b_pow,add_comm]
    rfl
  have h := (Subfield.mem_bot_iff_pow_eq_self _ _).mpr e
  have incl : (⊥ : Subfield (kL q)) ≤ (algebraMap (ZMod q.val) (kL q)).fieldRange := bot_le
  obtain ⟨x,hx⟩ := incl h
  exact ⟨x.val, by simpa [read_eq] using hx⟩

def chi : ℤ_[q]ˣ := cycl q (loc q (tau q))

lemma read_chi : read q (chi q) = b q * a q := by
  rw [read_eq, chi, ← cycl₁_val, cycl₁_tau_level_two,pow_succ]
  rfl

def rotor : Kq q :=
  ⟨0, -(chi q : ℤ_[q]), 1, (trace_lift q).choose, by simp⟩

lemma det_rotor : (rotor q).det = chi q := by
  apply Units.ext
  simp [GL2.val_det,rotor]

lemma rotor_e : act (rotor q) e₁ = e₂ := by rw [act_e₁]; rfl

/-- Residue eigen-coordinate. -/
def needle (x : Vec q) : kL q := read q x.1 + read q x.2 * a q

lemma needle_pow (x : Vec q) :
    needle q x ^ q.val = read q x.1 + read q x.2 * b q := by
  rw [needle,add_pow_char,mul_pow,read_pow,read_pow]; rfl

lemma needle_rotor (x) : needle q (act (rotor q) x) = a q * needle q x := by
  simp [needle,act,rotor,read_chi,(trace_lift q).choose_spec]
  ring

lemma needle_act (i : ℕ) (x) :
    needle q (act (rotor q ^ i) x) = a q ^ i * needle q x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', act_mul, needle_rotor, ih, pow_succ', mul_assoc]

lemma needle_inj {x y} (h : needle q x = needle q y) :
    read q x.1 = read q y.1 ∧ read q x.2 = read q y.2 := by
  have p := congrArg (· ^ q.val) h
  simp only [needle_pow] at p
  unfold needle at h
  have hy : read q x.2 = read q y.2 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (different q))
    linear_combination p - h
  rw [hy] at h
  exact ⟨add_right_cancel h,hy⟩

lemma needle_col (i : ℕ) : needle q (act (rotor q ^ i) e₁) = a q ^ i := by
  rw [needle_act]; simp [needle,e₁]

lemma needle_nonzero (g : Kq q) : needle q (act g e₁) ≠ 0 := by
  intro h
  obtain ⟨ha,hc⟩ := needle_inj q (y := (0,0)) (h.trans (by simp [needle]))
  rw [act_e₁] at ha hc
  simp only [map_zero] at ha hc
  have n := (g.unit.map (read q)).ne_zero
  simp [ha,hc] at n

def phase (g : Kq q) := needle q (act g e₁) ^ q.val / needle q (act g e₁)

lemma phase_root (g : Kq q) : phase q g ^ (q.val+1) = 1 := by
  have e (x) : (needle q x ^ q.val)^q.val = needle q x := by
    rw [needle_pow, add_pow_char,mul_pow,b_pow,read_pow,read_pow]; rfl
  rw [phase, div_pow, div_eq_one_iff_eq (pow_ne_zero _ (needle_nonzero _ _)),
    pow_succ,pow_succ,e, mul_comm]

lemma phase_one (g : Kq q) : phase q g = 1 ↔ line 1 g = line 1 1 := by
  rw [phase, div_eq_one_iff_eq (needle_nonzero _ _), needle_pow, needle, act_e₁,
    add_right_inj, ← sub_eq_zero, ← mul_sub,mul_eq_zero,
    or_iff_left (sub_ne_zero.mpr (different q)),line_eq_one]
  exact read_zero q _

lemma phase_mul (i : ℕ) (g : Kq q) :
    phase q (rotor q ^ i * g) = (b q / a q) ^ i * phase q g := by
  rw [phase, act_mul, needle_act, mul_pow,pow_right_comm (a q), phase, b, div_pow,div_mul_div_comm]

lemma phase_iff (i : ℕ) (g : Kq q) :
    phase q g = (b q / a q) ^ i ↔ line 1 g = line 1 (rotor q ^ i) := by
  obtain ⟨k,rfl⟩ : ∃ k, g = rotor q ^ i * k := ⟨_,(mul_inv_cancel_left _ _).symm⟩
  have ne : (b q / a q) ^ i ≠ 0 := pow_ne_zero _ (div_ne_zero (b_ne q) (a_ne q))
  rw [phase_mul,mul_eq_left₀ ne,phase_one,← line_mul_cancel (rotor q ^ i),mul_one]

/-- Each depth-one label occurs exactly once in the rotation. -/
lemma cycle (g : Kq q) :
    ∃! i : Fin (q.val+1), line 1 g = line 1 (rotor q ^ i.val) := by
  obtain ⟨i,hi,e⟩ := (ratio_prim q).eq_pow_of_pow_eq_one (phase_root q g)
  exact ⟨⟨i,hi⟩, (phase_iff ..).mp e.symm, fun j hj =>
    Fin.ext ((ratio_prim q).pow_inj j.isLt hi (((phase_iff ..).mpr hj).symm.trans e.symm))⟩

/-- Exact order of the rotation modulo q. -/
lemma order_rotor : orderOf (GL2.map PadicInt.toZMod (rotor q)) = q.val^2 - 1 := by
  rw [orderOf_eq_iff (Nat.pos_of_ne_zero (level_ne_zero (tame_degree q (by decide))))]
  simp_rw [← map_pow]
  constructor
  · have e (x) : needle q (act (rotor q ^ (q.val^2 - 1)) x) =
        needle q (act 1 x) := by rw [needle_act,(a_prim q).pow_eq_one,one_mul,act_one]
    obtain ⟨ha,hc⟩ := needle_inj q (e e₁)
    obtain ⟨hb,hd⟩ := needle_inj q (e e₂)
    rw [act_e₁,act_e₁,read_eq_read] at ha hc
    rw [act_e₂,act_e₂,read_eq_read] at hb hd
    rw [← map_one (GL2.map PadicInt.toZMod)]
    exact GL2.ext ha hb hc hd
  · intro i hi pos h
    rw [← map_one (GL2.map PadicInt.toZMod)] at h
    have ha := (read_eq_read q).mpr (congrArg GL2.a h)
    have hc := (read_eq_read q).mpr (congrArg GL2.c h)
    apply hi.not_ge
    apply Nat.le_of_dvd pos
    apply (a_prim q).dvd_of_pow_eq_one
    rw [← needle_col, needle, act_e₁]
    simp only [ha,hc,GL2.one_a,GL2.one_c,map_one,map_zero,zero_mul,add_zero]

end OAI.NumberTheory.RankCircuits.XL.Fiber.Rotor
