module
public import OAI.NumberTheory.ShaFiniteness.Jets.StampDisk
public import OAI.NumberTheory.ShaFiniteness.Jets.Arc

/-!
## Height of substitution on paths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Filter Jet

variable {E : Geo} {K : Amb} {P : Pt}

namespace Stamp

variable {x : Stamp E} {j k n : ℕ} {z z' : ℂ}

def Paid (x : Stamp E) (n : ℕ) (z : ℂ) : Prop := x.w.v z ≤ x.M ^ n

lemma Paid.inc (h : x.Paid j z) (hle : j ≤ n) : x.Paid n z :=
  le_trans h (pow_le_pow_right₀ x.one hle)

lemma Paid.raise [NeZero n] (h : x.Paid j z) (hle : j ≤ n*k) :
    (x.boost n).Paid k z := by
  simpa only [Paid,boost_M,boost_w,pow_mul] using h.inc hle

lemma paid_zero : x.Paid n 0 := by
  rw [Paid,map_zero]
  exact pow_nonneg x.pos.le _

lemma Paid.mul (h : x.Paid j z) (h' : x.Paid k z') : x.Paid (j+k) (z*z') := by
  rw [Paid,map_mul,pow_add]
  exact mul_le_mul h h' (x.w.v.nonneg _) (pow_nonneg x.pos.le _)

lemma paid_pow (h : x.w.v z ≤ x.M) (n) : x.Paid n (z ^ n) := by
  rw [Paid,map_pow]
  exact pow_le_pow_left₀ (x.w.v.nonneg _) h _

lemma loss (x : Stamp E) (n) : x.w.loss (n:ℕ) ≤ x.M ^ n := by
  have h : (n:ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rcases x.w.loss_cases n with ⟨h₁,h₂⟩|⟨h₁,-⟩
  · rw [h₁]; exact h.trans (pow_le_pow_left₀ (by norm_num) (by mist only [h₂]) _)
  · rw [h₁]; exact one_le_pow₀ x.one

lemma paid_sum {f : Fin k → ℂ} (h : ∀ i, x.Paid n (f i)) :
    x.Paid (k+n) (∑ i, f i) := by
  apply (x.w.v_sum _ _ (pow_nonneg x.pos.le n) (fun i _ => h i)).trans
  rw [Finset.card_univ,Fintype.card_fin,pow_add]
  exact mul_le_mul_of_nonneg_right (x.loss _) (pow_nonneg x.pos.le _)

def Ready (x : Stamp E) (L : Chart E P) :=
  (x.disk P).half.Holds L.t x.M ∧ (x.disk P).half.Price L (x.M^47)

variable {L M : Chart E P} {f : FF E}

lemma Ready.jet (h : x.Ready L) (hf : (x.disk P).half.Holds f (x.M^n)) (i : Fin k) :
    x.Paid (n+47*k) (cf i ((L.jet k).get f)) := by
  apply (hf.cauchy h.2 i).trans
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ x.one (by omega)

lemma Ready.change_pow (hL : x.Ready L) (hM : x.Ready M) (i j : Fin k) :
    x.Paid (48*k) (cf i (L.changeParam M k (ind ^ j.val))) := by
  rw [Chart.change_pow]
  exact (hM.jet (hL.1.pow _) i).inc (by omega)
lemma Ready.change (hL : x.Ready L) (hM : x.Ready M)
    {p : Jet k ℂ} (hp : ∀ i, x.Paid n (cf i p)) (i) :
    x.Paid (n+49*k) (cf i (L.changeParam M k p)) := by
  rw [expand p, map_sum,map_sum,show n+49*k = k+(n+48*k) by omega]
  apply paid_sum
  intro j
  rw [map_mul,← Jet.algebraMap_eq, AlgEquiv.commutes, Jet.algebraMap_eq,cf_con_mul]
  exact (hp j).mul (hL.change_pow hM i j)

/-- Cauchy-type estimate on readings along a path (uniform in both jet lengths). -/
def Funded (x : Stamp E) (a : Option (Arc E K)) :=
  ∀ {P f n}, (x.disk P).half.Holds f (x.M^n) → ∀ {k} (i : Fin k),
    x.Paid (n+96*k) (cf i ((along P a k).get f))

variable {a : Option (Arc E K)}

lemma Funded.move (h : x.Funded a) (hf : (x.disk P).Holds f (x.M^n)) (i : Fin j) (r : Fin k) :
    x.Paid (n+46*j+96*k) (cf r (cf i (((along P a k).move j).get f))) := by
  rw [Read.cf_move (along P a k) (hf.reg (x.disk P).mem)]
  apply h
  apply (hf.moving x.tiny i).mono
  rw [pow_add,pow_mul,Stamp.radius]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by mist only) (show _ ≤ x.M ^ 46 by mist only) _).trans
      (pow_le_pow_right₀ (one_le_pow₀ x.one) i.isLt.le))
    (pow_nonneg x.pos.le _)

end Stamp
open Stamp

namespace Postage

variable [NumberField K]

lemma ready {L : Chart E P} (h : L.Based K) :
    ∀ᶠ x in postage E, x.Ready L := chart h

lemma funded (a : Option (Arc E K)) :
    ∀ᶠ x in postage E, x.Funded a := by
  cases a with
  | none =>
    refine Eventually.of_forall ?_
    intro x P f n hf k i
    rw [along,Read.constantAt_get,Jet.algebraMap_eq,cf_con]
    split
    · exact Paid.inc hf.center (by omega)
    · exact paid_zero
  | some a =>
    filter_upwards [ready a.hL, ready a.hM, ready (Chart.based_std a.hL.point)] with x hL hM hS
    intro P f n hf k i
    rw [along, Read.atPoint_get, Arc.read_get,
      show n+96*k = n+47*k+49*k by omega]
    apply hM.change hS
    intro r
    apply hL.jet
    exact hf.shift _ (by simp [Disk.mem_iff])

end Postage
end OAI.NumberTheory.ShaFiniteness.Jets
