module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Spherical
public import OAI.NumberTheory.RankCircuits.XL.Auto.FlagCenter
public import OAI.NumberTheory.RankCircuits.XL.Auto.Elementary

/-!
# Stability of U at mirabolic level
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace Hecke

variable (q : Primes)

/-- Any lifts of residues. -/
def Lifts {ι : Type*} (f : ι → ℤ_[q]) : Prop :=
  Function.Bijective (fun i => PadicInt.toZMod (f i))

lemma lifts_fin : Lifts q (fun i : Fin q.val => (i.val : ℤ_[q])) := by
  unfold Lifts
  simp only [map_natCast]
  exact ⟨fin_injective q, fun y => ⟨⟨y.val,y.val_lt⟩,ZMod.natCast_zmod_val y⟩⟩

variable {q}

lemma Lifts.neg {ι : Type*} {f : ι → ℤ_[q]} (h : Lifts q f) :
    Lifts q (fun i => -f i) := by
  unfold Lifts
  simp only [map_neg]
  exact (Equiv.neg _).bijective.comp h

lemma Lifts.mul_unit {ι : Type*} {f : ι → ℤ_[q]} (h : Lifts q f)
    {a : ℤ_[q]} (m : IsUnit a) :
    Lifts q (fun i => f i * a) := by
  unfold Lifts
  simp only [map_mul]
  exact (m.map PadicInt.toZMod).unit.mulRight.bijective.comp h

def opposite (q : Primes) : Subgroup (Kq q) where
  carrier := {k | PadicInt.toZMod k.b = 0}
  one_mem' := map_zero _
  mul_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro x y hx hy
    simp [hx,hy]
  inv_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro x hx
    simp [GL2.inv_b,hx]

lemma mem_opposite (k : Kq q) : k ∈ opposite q ↔ PadicInt.toZMod k.b = 0 := Iff.rfl

variable {n : ℕ} {ι : Type*}

lemma Lifts.upper_reps {f : ι → ℤ_[q]} (h : Lifts q f) (hn : n ≠ 0) :
    Reps (flagOne q n) (flagOne q n ⊓ opposite q) (fun i => GL2.upper (f i)) where
  mem _ := upper_mem_flagOne ..
  cover k hk := by
    have d := (padic_isUnit _ _).mp (units_of_flag hn (flagOne_le_flag q n hk)).2
    obtain ⟨i,e⟩ := h.2 (PadicInt.toZMod k.b / PadicInt.toZMod k.d)
    dsimp only at e
    refine ⟨i,(flagOne q n).mul_mem ((flagOne q n).inv_mem (upper_mem_flagOne ..)) hk,?_⟩
    simp [mem_opposite,← GL2.upper_neg,e, d]
  unique i j m := h.1 (by
    have := (mem_opposite _).mp m.2
    simp [← GL2.upper_neg] at this
    dsimp
    linear_combination -this)

def A (q : Primes) : Gq q := GL2.diagA (uniformizer q)

lemma diag_move (k : Kq q) (h : k ∈ flagOne q n ⊓ opposite q) :
    ∃ k' ∈ flagOne q n, kin q k * A q = A q * kin q k' := by
  obtain ⟨b,e⟩ := (toZMod_eq_zero ..).mp ((mem_opposite _).mp h.2)
  let k' : Kq q := ⟨k.a,b,k.c * q.val,k.d,by
    convert k.unit using 1
    rw [e]; ring⟩
  obtain ⟨c,d⟩ := (mem_flagOne ..).mp h.1
  exact ⟨k',by simp [mem_flagOne,k',c,d],by ext <;> simp [A,k',e,mul_comm]⟩

variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X] {x : X}

lemma diag_stable (h : Stable q (flagOne q n) x) :
    Stable q (flagOne q n ⊓ opposite q) (hereG q (A q) • x) := by
  intro k hk
  obtain ⟨k',m,e⟩ := diag_move k hk
  rw [← mul_smul, ← hereG_kin, ← map_mul, e,map_mul,hereG_kin,mul_smul,h k' m]

lemma Up_trace (q : Primes) (x : X) :
    Up q x = ∑ i : Fin q.val, hereK q (GL2.upper (i.val : ℤ_[q])) • hereG q (A q) • x := by
  simp_rw [Up_eq,alpha,map_mul,mul_smul,← hereG_kin,kin_upper,PadicInt.coe_natCast]
  rfl

lemma Up_lifts_trace [Fintype ι] {f : ι → ℤ_[q]} (l : Lifts q f)
    (h : Stable q (flagOne q n) x) :
    Up q x = ∑ i, hereK q (GL2.upper (f i)) • hereG q (A q) • x := by
  have hn := n.succ_ne_zero
  have s := diag_stable (h.mono (flagOne_anti q (Nat.le_succ n)))
  rw [Up_trace]
  refine (((lifts_fin q).upper_reps hn).map (hereK q) (hereK_injective q)).trace_eq
    ((l.upper_reps hn).map (hereK q) (hereK_injective q)) ?_
  rintro _ ⟨k,m,rfl⟩
  exact s k m

lemma Up_lifts [Fintype ι] {f : ι → ℤ_[q]} (l : Lifts q f)
    (h : Stable q (flagOne q n) x) :
    Up q x = ∑ i, hereG q (GL2.upper (f i : ℚ_[q]) * A q) • x := by
  simp_rw [Up_lifts_trace l h,← hereG_kin,kin_upper,map_mul,mul_smul]

end Hecke

variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X] {x : X}
  {q : Primes} {n : ℕ}

lemma Stable.mira_Up (h : Stable q (flagOne q n) x) (hn : n ≠ 0) :
    Stable q (flagOne q n) (Up q x) := by
  rw [Hecke.Up_trace]
  exact ((Hecke.lifts_fin q).upper_reps hn).stable (Hecke.diag_stable h)

lemma Stable.flag_Up (h : Stable q (flag q n) x) (hn : n ≠ 0) :
    Stable q (flag q n) (Up q x) := by
  rw [← flagOne_sup_center] at *
  apply ((h.mono le_sup_left).mira_Up hn).sup
  intro z hz
  have c := hereK_mem_center q hz
  rw [Up, ← Batch.commute_shift _ _ (fun _ => (Subgroup.mem_center_iff.mp c _).symm),
    (h.mono le_sup_right) z hz]

lemma Fixed.gamma1_Up {N : ℕ} (h : Fixed (Level.gamma1 N) x)
    (hN : N ≠ 0) (d : q.val ∣ N) :
    Fixed (Level.gamma1 N) (Up q x) := by
  intro l
  rcases eq_or_ne l q with rfl|ne
  · exact (h l).mira_Up (l.property.factorization_pos_of_dvd hN d).ne'
  exact (h l).Up_away ne

lemma Fixed.gamma0_Up {N : ℕ} (h : Fixed (Level.gamma0 N) x)
    (hN : N ≠ 0) (d : q.val ∣ N) :
    Fixed (Level.gamma0 N) (Up q x) := by
  intro l
  rcases eq_or_ne l q with rfl|ne
  · exact (h l).flag_Up (l.property.factorization_pos_of_dvd hN d).ne'
  exact (h l).Up_away ne

end OAI.NumberTheory.RankCircuits.XL.Auto
