module
public import OAI.NumberTheory.RankCircuits.XL.Auto.GL2
public import OAI.NumberTheory.RankCircuits.XL.North.Prime
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable (q : Primes)

abbrev k : Type := ZMod q
abbrev G : Type := GL2 (k q)

def n : ℕ := q.val - 1
def m : ℕ := q.val + 1

scoped instance : NeZero (n q) := ⟨by have := q.property.two_le; unfold n; omega⟩
scoped instance : NeZero (m q) := ⟨by unfold m; omega⟩
scoped instance : Fintype (G q) := Fintype.ofFinite _

theorem n_add : n q + 1 = q.val := by have := q.property.two_le; unfold n; omega
theorem n_add_two : n q + 2 = m q := by unfold m; have := n_add q; omega
theorem cast_n {K} [Ring K] : (n q : K) = q.val - 1 := by
  rw [← n_add q,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
theorem cast_m {K} [Semiring K] : (m q : K) = q.val + 1 := by simp [m]
theorem period : q.val ^ 2 - 1 = n q * m q := by
  unfold m; rw [← n_add q]; apply Nat.sub_eq_of_eq_add; ring


/-- Split and nonsplit generators. No compatibility between them needed. -/
structure Strings where
  a : (k q)ˣ
  B : G q
  split : orderOf a = n q
  nonsplit : orderOf B = n q * m q

theorem card_k : Fintype.card (k q) = q.val := ZMod.card q
theorem card_units : Fintype.card ((k q)ˣ) = n q := by
  rw [Fintype.card_units,card_k]; rfl

abbrev u : G q := upper 1

variable {q}

def Strings.D (S : Strings q) : G q := diagA S.a

theorem unit_pow (x : (k q)ˣ) : x ^ n q = 1 := by
  rw [← card_units]; exact pow_card_eq_one

theorem Strings.D_pow (S : Strings q) : S.D ^ n q = 1 := by
  rw [D,← map_pow,unit_pow,map_one]

theorem upper_pow (x : k q) (i : ℕ) : upper x ^ i = upper (i * x) := by
  induction i with
  | zero => simp
  | succ _ ih => rw [pow_succ,ih,← upper_add,Nat.cast_succ,add_mul,one_mul]

theorem diag_upper (y : (k q)ˣ) (x : k q) :
    diagA y * upper x = upper ((y : k q) * x) * diagA y := by
  ext <;> simp

theorem u_power (x : k q) : ∃ i : ℕ, u q ^ i = upper x :=
  ⟨x.val,by simp [u,upper_pow]⟩

theorem u_conj {x : k q} (h : x ≠ 0) : IsConj (upper x) (u q) := by
  refine (isConj_iff.mpr ⟨diagA (Units.mk0 x h),?_⟩).symm
  simp [u,diag_upper]

theorem upper_diag {X : G q} (h : X.c = 0) : X.a ≠ 0 ∧ X.d ≠ 0 := by
  simpa [h] using X.unit.ne_zero

theorem big {X : G q} (h : orderOf X = n q * m q) : X.c ≠ 0 := by
  intro z
  have vals (i : ℕ) : (X ^ i).a = X.a ^ i ∧ (X ^ i).c = 0 ∧ (X ^ i).d = X.d ^ i := by
    induction i with
    | zero => simp
    | succ _ ih => simp [pow_succ,z,ih.1,ih.2.1,ih.2.2]
  have e (y : k q) (nz : y ≠ 0) : y ^ n q = 1 :=
    congrArg Units.val (unit_pow (Units.mk0 _ nz))
  have f : X ^ n q = upper (X ^ n q).b := by
    obtain ⟨ha,hc,hd⟩ := vals (n q)
    obtain ⟨a,d⟩ := upper_diag z
    ext
    · exact ha.trans (e _ a)
    · rfl
    · exact hc
    · exact hd.trans (e _ d)
  have dv : n q * m q ∣ n q * q.val := by
    rw [← h,orderOf_dvd_iff_pow_eq_one,pow_mul,f,upper_pow]
    simp [k]
  have lt := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self q.val) (NeZero.pos (n q))
  exact Nat.not_le_of_gt lt (Nat.le_of_dvd (Nat.mul_pos (NeZero.pos _) q.property.pos) dv)

/-- Matrix action on a column. -/
def act (X : G q) : Module.End (k q) (k q × k q) where
  toFun v := (X.a * v.1 + X.b * v.2, X.c * v.1 + X.d * v.2)
  map_add' := by intros; ext <;> simp <;> ring
  map_smul' := by intros; ext <;> simp <;> ring

theorem act_mul (X Y : G q) (v) :
    act (X * Y) v = act X (act Y v) := by
  ext <;> simp [act] <;> ring

theorem basis {v : k q × k q} (hv : v ≠ 0) :
    ∃ X : G q, act X (1,0) = v := by
  obtain ⟨x,y⟩ := v
  by_cases h : x = 0
  · subst x
    have nz : y ≠ 0 := fun z => hv (by cases z; rfl)
    exact ⟨⟨0, -1, y, 0, by simpa⟩,by simp [act]⟩
  · exact ⟨⟨x, 0, y, 1, by simpa⟩,by simp [act]⟩

namespace Strings

variable (S : Strings q) {X Y : G q}

theorem central_eq (hx : Commute S.B X) (hy : Commute S.B Y)
    {v : k q × k q} (hv : v ≠ 0) (e : act X v = act Y v) : X = Y := by
  have e' : act X (act S.B v) = act Y (act S.B v) := by
    rw [← act_mul,← act_mul, ← hx.eq,← hy.eq,act_mul,act_mul,e]
  obtain ⟨M,rfl⟩ := basis hv
  let Z := M⁻¹ * S.B * M
  have inter : M * Z = S.B * M := by simp [Z,mul_assoc]
  have nz : Z.c ≠ 0 :=
    big ((SemiconjBy.orderOf_eq _ inter).trans S.nonsplit)
  rw [← act_mul,← act_mul] at e
  rw [← act_mul S.B,← inter,act_mul M,← act_mul X,← act_mul Y] at e'
  apply mul_right_cancel (b := M)
  generalize X * M = A, Y * M = B at *
  simp [act] at e
  simp [act,e.1,e.2,nz] at e'
  exact GL2.ext e.1 e'.1 e.2 e'.2

theorem upper_central (hx : Commute S.B X) (z : X.c = 0) : ∃ t, X = scalar t := by
  refine ⟨Units.mk0 X.a (upper_diag z).1,
    S.central_eq hx (scalar_commute ..).symm (v := (1,0)) (by simp) ?_⟩
  simp [act,z]

theorem scalar_index {i : ℕ} {t} (e : S.B ^ i = scalar t) : m q ∣ i := by
  have h : n q * m q ∣ n q * i := by
    rw [← S.nonsplit, orderOf_dvd_iff_pow_eq_one,mul_comm,pow_mul,e,
      ← map_pow,unit_pow,map_one]
  exact (Nat.mul_dvd_mul_iff_left (NeZero.pos _)).mp h

def twist (i : ℕ) (s : (k q)ˣ) : G q := S.B ^ i * scalar s

theorem twist_comm (i s) : Commute S.B (S.twist i s) :=
  ((Commute.refl _).pow_right _).mul_right (scalar_commute ..).symm

theorem twist_index {i j : ℕ} (hi : i < m q) (hj : j < m q) {s t}
    (e : S.twist i s = S.twist j t) : i = j ∧ s = t := by
  wlog h : i ≤ j generalizing i j s t
  · obtain ⟨rfl,rfl⟩ := this hj hi e.symm (by omega)
    exact ⟨rfl,rfl⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold twist at e
  rw [pow_add,mul_assoc,mul_right_inj] at e
  have div : m q ∣ r := by
    apply S.scalar_index (t := s * t⁻¹)
    rw [map_mul,map_inv,e,mul_inv_cancel_right]
  have : r = 0 := by
    by_contra ne
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) div
    omega
  subst r
  rw [pow_zero,one_mul] at e
  exact ⟨rfl, Units.ext (congrArg GL2.a e)⟩

theorem central_form (hx : Commute S.B X) :
    ∃ i < m q, ∃ s, X = S.twist i s := by
  let col (Y : G q) : {v : k q × k q // v ≠ 0} :=
    ⟨act Y (1,0), by
      intro h
      have g := congrArg (act Y⁻¹) h
      rw [map_zero,← act_mul,inv_mul_cancel] at g
      simp [act] at g⟩
  have inj {X Y} (u : Commute S.B X) (v : Commute S.B Y)
      (e : col X = col Y) : X = Y :=
    S.central_eq u v (v := (1,0)) (by simp) (congrArg Subtype.val e)
  have b : Function.Bijective (fun z : Fin (m q) × (k q)ˣ => col (S.twist z.1 z.2)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨⟨i,hi⟩,s⟩ ⟨⟨j,hj⟩,t⟩ e
      obtain ⟨rfl,rfl⟩ := S.twist_index hi hj
        (inj (S.twist_comm i s) (S.twist_comm j t) e)
      rfl
    · rw [Fintype.card_subtype_compl (· = 0), Fintype.card_prod,Fintype.card_fin,
        card_units,Fintype.card_prod,card_k,mul_comm,← sq,← period]
      simp
  obtain ⟨⟨i,s⟩,e⟩ := b.2 (col X)
  exact ⟨i,i.isLt,s,inj hx (S.twist_comm ..) e.symm⟩

theorem B_pow : ∃ t, S.B ^ m q = scalar t := by
  obtain ⟨i,hi,t,e⟩ := S.central_form ((Commute.refl S.B).pow_right (m q))
  have f : S.B ^ (m q - i) = scalar t := by
    apply mul_left_cancel (a := S.B ^ i)
    rw [← pow_add,Nat.add_sub_cancel' hi.le]
    exact e
  have g := Nat.le_of_dvd (Nat.sub_pos_of_lt hi) (S.scalar_index f)
  exact ⟨t, by rwa [← (show m q - i = m q by omega)]⟩

theorem B_big {i} (pos : 0 < i) (l : i < m q) : (S.B ^ i).c ≠ 0 := by
  intro z
  obtain ⟨t,e⟩ := S.upper_central ((Commute.refl _).pow_right _) z
  exact Nat.not_le_of_gt l (Nat.le_of_dvd pos (S.scalar_index e))

theorem a_bij : Function.Bijective (fun i : Fin (n q) => S.a ^ i.val) := by
  rw [Fintype.bijective_iff_injective_and_card,card_units,Fintype.card_fin]
  exact ⟨fun i j e => Fin.ext (pow_injOn_Iio_orderOf (by rw [S.split]; exact i.isLt)
    (by rw [S.split]; exact j.isLt) e),rfl⟩

end Strings
end OAI.NumberTheory.RankCircuits.XL.DL
