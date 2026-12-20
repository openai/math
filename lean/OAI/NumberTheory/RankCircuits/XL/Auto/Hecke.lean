module

public import OAI.NumberTheory.RankCircuits.XL.Auto.FixedAdd

/-!
# Hecke operators
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

namespace Hecke

variable (q : Primes)

/-- w = [[0,1],[-q^n,0]]. -/
def w (n : ℕ) : Gq q :=
  GL2.turn⁻¹ * GL2.diagA (uniformizer q ^ n)

def alpha (i : Fin q.val) : Gq q :=
  GL2.upper (i.val : ℚ_[q]) * GL2.diagA (uniformizer q)

def beta : Gq q :=
  GL2.diagD (uniformizer q)

/-- Coset representatives k∞=1, k_i=[[i,-1],[1,0]]. -/
def neighbor : Option (Fin q.val) → Kq q
  | none => 1
  | some i => GL2.upper (i.val : ℤ_[q]) * GL2.turn

def lower (n : ℕ) (i : Fin q.val) : Kq q :=
  GL2.lower ((i.val : ℤ_[q]) * (q.val : ℤ_[q]) ^ n)

end Hecke

variable (q : Primes)

/-- Atkin-Lehner element. -/
def Wq (n : ℕ) : GA := hereG q (Hecke.w q n)

/-- Scalar q at q. -/
def Zq : GA := hereG q (GL2.scalar (uniformizer q))

lemma Zq_mem_center : Zq q ∈ Subgroup.center GA :=
  hereG_mem_center _ (GL2.scalar_mem_center _)


/-- Generic finite sum of translates at q. -/
structure Batch where
  ι : Type
  [fin : Fintype ι]
  term : ι → Gq q

attribute [instance] Batch.fin

namespace Hecke

def upBatch : Batch q := {ι := Fin q.val, term := alpha q}

def transfer : Option (Fin q.val) → Gq q
  | none => beta q
  | some i => alpha q i

def batch : Batch q := {ι := Option (Fin q.val), term := transfer q}

def lowerBatch : ℕ → Batch q
  | 0 => {ι := Empty, term := Empty.elim}
  | 1 => {ι := Option (Fin q.val), term := fun i => kin q (neighbor q i)}
  | n + 2 => {ι := Fin q.val, term := fun i => kin q (lower q (n+1) i)}

end Hecke

variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X]

def Batch.act {q : Primes} (b : Batch q) : X → X :=
  curtain (fun x => ∑ i, hereG q (b.term i) • x)

lemma Batch.act_eq {q : Primes} (b : Batch q) (x : X) :
    b.act x = ∑ i, hereG q (b.term i) • x :=
  congrFun (curtain_eq _) x

/-- U_q on vectors of Iwahori (or deeper Borel) level. -/
def Up : X → X := (Hecke.upBatch q).act

/-- Unramified Hecke operator, on all vectors (usually only used on spherical vectors). -/
def Hec : X → X := (Hecke.batch q).act

/-- Trace from level q^n to q^(n-1), and zero for n=0. -/
def Lower (n : ℕ) : X → X := (Hecke.lowerBatch q n).act

structure New (n : ℕ) (x : X) : Prop where
  stable : Stable q (flag q n) x
  left : Lower q n x = 0
  right : Lower q n (Wq q n • x) = 0

lemma Up_eq (x : X) :
    Up q x = ∑ i, hereG q (Hecke.alpha q i) • x :=
  (Hecke.upBatch q).act_eq x

lemma Hec_formula (x : X) :
    Hec q x = ∑ i, hereG q (Hecke.transfer q i) • x :=
  (Hecke.batch q).act_eq x

lemma Hec_eq (x : X) :
    Hec q x = Up q x + hereG q (Hecke.beta q) • x := by
  rw [Hec_formula, Up_eq, Fintype.sum_option, add_comm]
  rfl

@[simp] lemma Lower_zero_idx (x : X) : Lower q 0 x = 0 := by
  rw [Lower, Batch.act_eq]
  change (∑ _ : Empty, _) = 0
  simp

lemma Lower_one (x : X) :
    Lower q 1 x = ∑ i, hereK q (Hecke.neighbor q i) • x :=
  (Hecke.lowerBatch q 1).act_eq x

lemma Lower_succ_succ (n : ℕ) (x : X) :
    Lower q (n + 2) x = ∑ i, hereK q (Hecke.lower q (n+1) i) • x :=
  (Hecke.lowerBatch q (n + 2)).act_eq x

@[simp] lemma new_zero_iff (x : X) : New q 0 x ↔ Sph q x := by
  constructor
  · intro h; simpa using h.stable
  · intro h; exact ⟨by simpa, by simp, by simp⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
