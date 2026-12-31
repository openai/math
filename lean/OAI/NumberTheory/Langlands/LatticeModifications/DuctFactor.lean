module

public import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch
public import OAI.NumberTheory.Langlands.LatticeModifications.Duct
import OAI.NumberTheory.Langlands.LatticeModifications.CrownTwilight
import OAI.NumberTheory.Langlands.ValuationFraction

/-!
# Factoring a duct: ramification and retag
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace WildSpring

open Wall Polynomial
variable {G : Ground} {K : FieldOver G}

def through (d : ℝ) (n : Option ℕ+) : WithTop ℝ := n.elim ⊤ fun n => ↑(d * n.val)

namespace Branch
variable (b : Branch G) {s t : unitBall K.K}

def Streams (s t : unitBall K.K) : Prop := aeval t b.f = s

lemma of_reaches (hs : s ≠ 0) (hs' : ‖s‖ < 1) (ht : ‖t‖ < 1)
    (h : Signet.reachesParam K s t) : ∃ b : Branch G, b.Streams s t := by
  obtain ⟨f,hf⟩ := h
  change s = K.evalAt t f at hf
  subst s
  obtain ⟨e,⟨u,rfl⟩,-,ne⟩ := K.locate_split (x:=f) (y:=0) ht
    ((K.residue_evalAt ht _).symm.trans <| K.residue_eq_zero.mpr hs')
    eval_zero (by simpa using hs)
  have hz : u.eval 0 ≠ 0 := by
    change (X ^ e.val * u).coeff e.val ≠ (0 : G.k[X]).coeff e.val at ne
    rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,coeff_zero] at ne
    exact ne
  exact ⟨⟨e,u,hz⟩, rfl⟩

lemma unit (ht : ‖t‖ < 1) : ‖aeval t b.u‖ = 1 :=
  le_antisymm (aeval t b.u).property (le_of_not_gt fun h =>
    b.start ((K.residue_evalAt ht _).symm.trans (K.residue_eq_zero.mpr h)))

variable {b}


lemma Streams.norm (h : b.Streams s t) (ht : ‖t‖ < 1) :
    ‖s‖ = ‖t‖ ^ b.e.val := by
  unfold Streams at h
  rw [← h,f,map_mul,map_pow,aeval_X,norm_mul,norm_pow,b.unit ht,mul_one]

lemma Streams.through_eq (h : b.Streams s t) (ht : ‖t‖ < 1) (n) :
    through (-Real.log ‖s‖) n = through (-Real.log ‖t‖) (b.stretch n) := by
  cases n with
  | none => rfl
  | some n =>
    change WithTop.some (-Real.log ‖s‖ * n.val) =
      WithTop.some (-Real.log ‖t‖ * ((b.e.val * n.val : ℕ) : ℝ))
    rw [h.norm ht,Real.log_pow,Nat.cast_mul]
    congr 1
    ring

end Branch

lemma power_dvd {d : ℝ} (hd : 0 < d) {n m : Option ℕ+}
    (h : through d n ≤ through d m) {C : Type} [CommSemiring C] (t : C) :
    Precision.power t n ∣ Precision.power t m := by
  cases m with
  | none => exact dvd_zero _
  | some m =>
    cases n with
    | none => exact (WithTop.not_top_le_coe _ h).elim
    | some n =>
      have le : d*n.val ≤ d*m.val := WithTop.coe_le_coe.mp h
      exact pow_dvd_pow _ (Nat.cast_le.mp ((mul_le_mul_iff_right₀ hd).mp le))

lemma dvd_of_eval {t : unitBall K.K} (ht : t ≠ 0) (ht' : ‖t‖ < 1)
    {n} {q : G.k[X]} (h : Precision.power t n ∣ aeval t q) :
    Precision.power X n ∣ q := by
  cases n with
  | none =>
    have eq := zero_dvd_iff.mp h
    exact zero_dvd_iff.mpr (K.evalAt_injective ht' ht (eq.trans (map_zero _).symm))
  | some n =>
    have bound : ‖K.evalAt t q‖ ≤ ‖t^n.val‖ := unitBall.dvd_iff_norm_le.mp h
    apply X_pow_dvd_iff.mpr
    intro e he
    induction e using Nat.strong_induction_on with
    | h e ih =>
      by_contra ne
      rw [K.norm_evalAt ht' (X_pow_dvd_iff.mpr <| fun i hi =>
        ih i hi (hi.trans he)) ne, norm_pow] at bound
      exact not_lt_of_ge bound (pow_lt_pow_right_of_lt_one₀
        (norm_pos_iff.mpr ht) ht' he)

lemma lock_branch {b : Branch G} {s t : unitBall K.K}
    (h : b.Streams s t) (ht : ‖t‖ < 1)
    {z q n} (hq : lockAt K z s q n) :
    lockAt K z t (q.comp b.f) (b.stretch n) := by
  have d : Precision.power t (b.stretch n) ∣ Precision.power s n := by
    cases n with
    | none => exact dvd_zero _
    | some n =>
      change t ^ (b.e.val * n.val) ∣ s ^ n.val
      rw [unitBall.dvd_iff_norm_le,norm_pow,norm_pow,h.norm ht,pow_mul]
  obtain ⟨a,ha⟩ := d
  obtain ⟨e,r⟩ := hq
  exact ⟨a*e,by rw [r,ha,mul_assoc,aeval_comp,h]⟩

lemma lock_congruence {t : unitBall K.K} (ht : t ≠ 0) (ht' : ‖t‖ < 1)
    {z q n q' n'}
    (h : through (-Real.log ‖t‖) n ≤ through (-Real.log ‖t‖) n')
    (hq : lockAt K z t q n) (hq' : lockAt K z t q' n') :
    Precision.power X n ∣ q' - q := by
  have d := power_dvd (neg_pos.mpr <| Real.log_neg (norm_pos_iff.mpr ht) ht') h t
  obtain ⟨e,r⟩ := hq
  obtain ⟨e',r'⟩ := hq'
  have w := congrArg (fun x => WittVector.coeff x 0) (r.symm.trans r')
  rw [K.coeff0_adjust,K.coeff0_adjust,neg_inj] at w
  apply dvd_of_eval ht ht'
  have eq : aeval t q' - aeval t q =
      Precision.power t n * e - Precision.power t n' * e' := by
    rw [sub_eq_sub_iff_add_eq_add,← w,add_comm]
  rw [map_sub,eq]
  exact dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_left d _)

end WildSpring

open Wall
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {I : Type}

open WildSpring Polynomial

lemma Signet.Duct.factor {a a' : Signet l I} (h : a.Duct a') :
    ∃ b : Branch l.ground, b.Streams a.t a'.t ∧
      (∀ i j, Precision.power X (b.stretch (a.N i j)) ∣
        (a'.q i j) - (a.q i j).comp b.f) ∧
      ∀ i j, Precision.power (X : l.ground.k[X]) (b.stretch (a.N i j)) ∣
        Precision.power X (a'.N i j) := by
  obtain ⟨z,hz,hz'⟩ := h.fits
  obtain ⟨b,hb⟩ := Branch.of_reaches a.nonzero a.small a'.small h.param
  have hi (i j) : through (-Real.log ‖a'.t‖) (b.stretch (a.N i j)) ≤ a'.radius i j :=
    (hb.through_eq a'.small _).symm.le.trans (h.radius i j)
  exact ⟨_,hb,fun i j => lock_congruence a'.nonzero a'.small (hi i j)
    (lock_branch hb a'.small (hz i j)) (hz' i j),
    fun i j => power_dvd a'.positive (hi i j) _⟩

end OAI.NumberTheory.Langlands.LatticeModifications
