module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma.Pulse
public import OAI.NumberTheory.Langlands.LatticeModifications.Escape.Carry

/-!
# Hitting a turn through exact carry arithmetic
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma

open Tori LatticeModifications.Escape Bands _root_.OAI.NumberTheory.Langlands.Witt Tags.String
open Gauge (Congr)
open Finset

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} (c : a.Chroma)

abbrev axis {d : Bool} (r : Cog S d) : a.Key := .inl ⟨d,r⟩

variable {c} {t : ℝ} {k : ℕ}

private lemma hit (gift : c.Gift) (ht : loud p t) (hk : ready p t k)
    {d : Bool} {r : Cog S d} {j : Fin (a.width (axis r))} {m : ℕ}
    (eq : keyStart (axis r) j * t = m * interval p) (n : ℕ) (v : WI p) {y}
    (hy : y ∈ c.register (deadline t (axis r) j) (axis r))
    (disp : cut p t (c.displacement k d n (a.width (axis r))) =
      emit p t (c.base (axis r) ^ j.val * c.tone ^ m + y +
        c.base (axis r) ^ a.width (axis r) * v)) :
    c.Hit t (axis r) j := by
  have tone : c.tone ^ m ∈ safe p t :=
    Tags.integralDepth_antitone ((onset_lower c ht.pos.le _ _).trans eq.le) (c.tone_bound m)
  have small : y ∈ safe p t :=
    c.register_le (fun _ => (mono_runup c ht ..).lower _) hy
  have gh := gift ht.pos hk d r n _ _ (add_mem (Ideal.mul_mem_left _ _ tone) small) disp
  exact ⟨_,eq,_,gh,by rwa [add_sub_cancel_left]⟩

section High

/-- Sum of positive Frobenius exponents up to cutoff k. -/
def glint (p : Nat.Primes) (k : ℕ) := ∑ i ∈ range k, p.val ^ (i+1)

variable (c)

private lemma pulse_clear (k : ℕ) :
    (p.val : WR p)^k * (c.pulse k).val =
      embed p (∏ i ∈ range k, ((p.val : WI p) - c.tone ^ (p.val ^ (i+1)))) := by
  have id : pu ^ k * c.pulse k = ∏ i ∈ range k, c.overtone (i+1) := by
    simp [pulse,prod_div_distrib]
  rw [← pu_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,id]
  change Units.coeHom _ _ = _
  rw [map_prod,map_prod]
  exact prod_congr rfl fun _ _ => c.overtone_val _

private lemma high_formula (k j w : ℕ) :
    c.displacement k true (p.val^(k*w+j)) w =
      embed p ((p.val : WI p)^j *
        (∏ i ∈ range k, ((p.val : WI p) - c.tone ^ (p.val ^ (i+1))))^w) := by
  rw [map_mul,map_pow,map_pow, ← pulse_clear,map_natCast,
    displacement,keyUnit,ite_eq_left rfl,Nat.cast_pow]
  ring

private lemma glint_tail {i : a.Key} (hi : a.brightKey i = true) (ht : 0 ≤ t)
    (j : Fin (a.width i)) (eq : keyStart i j * t =
      (glint p k * a.width i : ℕ) * interval p)
    {v : ℕ} (hv : 0 < v) (le : j.val + v < a.width i) :
    atPitch (deadline t i j) i ⟨j.val+v,le⟩ ≤
      (glint p k * (a.width i-v) : ℕ) * interval p := by
  have wp : (0:ℝ) < a.width i := by exact_mod_cast a.width_pos i
  rw [deadline_later _ (show j < (⟨_,le⟩ : Fin _) from Nat.lt_add_of_pos_right hv)]
  rw [Nat.cast_mul] at eq ⊢
  rw [Nat.cast_sub (by omega),mul_sub,sub_mul, ← eq]
  have bnd : glint p k * interval p ≤ t / (2*a.width i) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (keyStart_max i j) ht
    rw [eq] at this
    linarith
  simp only [keyStart_if,hi,ite_true,Nat.cast_add]
  linear_combination (v:ℝ) * bnd

variable {c}

lemma Gift.high (gift : c.Gift) (ht : loud p t) (hk : ready p t k) (even : Even k)
    (r : Cog S true) (j : Fin (a.width (axis r)))
    (eq : keyStart (axis r) j * t = (glint p k * a.width (axis r) : ℕ) * interval p) :
    c.Hit t (axis r) j := by
  let i : a.Key := axis r
  let w := a.width i
  obtain ⟨coeff,u,c0,form⟩ := high_carry c.tone (p.val : WI p)
    (fun n => p.val ^ (n+1)) k (glint p k) rfl w j.val
  rw [(even.mul_right w).neg_one_pow] at c0
  let term (v : ℕ) := c.base i ^ (j.val + v) * c.tone ^ (glint p k * (w-v)) * coeff v
  let s := range (w - j.val)
  have mem : ∑ v ∈ s.erase 0, term v ∈ c.register (deadline t i j) i := by
    apply sum_mem
    intro v hv
    obtain ⟨ne,lv⟩ := mem_erase.mp hv
    have le : j.val + v < w := by have := mem_range.mp lv; omega
    exact Ideal.mul_mem_right _ _ (c.digit ⟨_,le⟩ (Tags.integralDepth_antitone
      (glint_tail rfl ht.pos.le j eq (Nat.pos_of_ne_zero ne) le) (c.tone_bound _)))
  apply hit gift ht hk eq (p.val^(k*w+j.val)) u mem
  have split := sum_erase_add _ term (show 0 ∈ s from mem_range.mpr (Nat.sub_pos_of_lt j.isLt))
  have zero : term 0 = c.base i ^ j.val * c.tone ^ (glint p k * w) := by simp [term,c0]
  rw [high_formula,form]
  change (emit p t) (c.base i ^ w * u + ∑ v ∈ s, term v) =
    (emit p t) (c.base i ^ j.val * c.tone ^ (glint p k * w) +
        (∑ v ∈ s.erase 0, term v) + c.base i ^ w * u)
  rw [← split,zero,add_comm _ (c.base i ^ j.val * _),add_comm]

end High

section Low

variable (c)

private def mist : WR p := ((pu : (WR p)ˣ)⁻¹).val * embed p c.tone ^ p.val

private lemma mist_eq : (p.val : WR p) * c.mist = (embed p c.tone)^p.val := by
  rw [mist, ← mul_assoc, ← pu_val,Units.mul_inv,one_mul]

private def swirl (i : ℕ) := c.tone ^ (p.val ^ (i+1) - p.val)

private lemma pulse_mist (k : ℕ) :
    (c.pulse k).val = ∏ i ∈ range k, (1 - c.mist * embed p (c.swirl i)) := by
  change Units.coeHom _ (c.pulse k) = _
  rw [pulse,map_prod]
  refine prod_congr rfl fun i _ => ?_
  apply (pu : (WR p)ˣ).isUnit.mul_right_inj.mp
  have eq : pu * (c.overtone (i+1) / pu) = c.overtone (i+1) := by rw [mul_comm,div_mul_cancel]
  change (pu : (WR p)ˣ).val * (c.overtone (i+1) / pu).val = _
  rw [← Units.val_mul,eq,overtone_val,map_sub,map_natCast,map_pow,pu_val,mul_sub,mul_one,
    ← mul_assoc,mist_eq,swirl,map_pow, ← pow_add]
  rw [Nat.add_sub_of_le (le_self_pow₀ p.prop.pos (Nat.succ_ne_zero _))]

private lemma low_formula (k : ℕ) {m w : ℕ} (hle : w ≤ m) :
    c.displacement k false (p.val ^ (m-w)) w * (c.pulse k).val ^ w = (p.val : WR p)^m := by
  have eq : c.keyUnit k false * c.pulse k = pu := div_mul_cancel _ _
  rw [displacement,mul_assoc, ← mul_pow, ← Units.val_mul,eq,pu_val,
    Nat.cast_pow, ← pow_add,Nat.sub_add_cancel hle]

private lemma low_displace {m w : ℕ} (eq : t = 2 * (m * interval p)) (hm : 0 < m)
    (wp : w < p.val) (wm : w ≤ m) (div : w.factorial * p.val^w ∣ m) (j k : ℕ) :
    ∃ u v, cut p t (c.displacement k false (p.val ^ (m+j-w)) w) =
      emit p t (c.β.α^j * c.tone^m + u * c.tone^(m+1) + c.β.α^w * v) := by
  have mist : p.val * cut p t c.mist = (emit p t c.tone)^p.val := by
    rw [← map_natCast (cut p t) p.val,← map_mul,mist_eq,map_pow]
    rfl
  have nil : (emit p t c.tone) ^ (p.val * m) = 0 := by
    rw [← map_pow,emit,cut,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem]
    change _ ∈ (dep p t).comap (embed p)
    rw [dep,embed,Tags.comap_depth]
    exact Tags.integralDepth_antitone (by
      rw [eq,Nat.cast_mul, ← mul_assoc]
      have := interval_pos p
      gcongr; exact_mod_cast p.prop.two_le) (c.tone_bound _)
  obtain ⟨v,u,e⟩ := low_carry (emit p t) mist nil wp hm div j k c.swirl
  refine ⟨u,v,?_⟩
  rw [show (p.val : WI p) - c.tone = c.β.α from c.βeq.symm, mul_comm v] at e
  apply (((c.pulse k).isUnit.pow w).map (cut p t)).mul_left_inj.mp
  rw [← map_mul,low_formula c k (wm.trans (Nat.le_add_right ..)),map_pow,map_natCast,e,
    pulse_mist,map_pow,map_prod]
  simp only [map_sub,map_one,map_mul,emit,RingHom.comp_apply]

variable {c}

lemma Gift.low (gift : c.Gift) (ht : loud p t)
    (r : Cog S false) {m : ℕ} (wm : a.width (axis r) ≤ m)
    (div : (a.width (axis r)).factorial * p.val ^ a.width (axis r) ∣ m)
    (eq : t = 2 * (m * interval p)) (j) :
    c.Hit t (axis r) j := by
  obtain ⟨k,hk⟩ := ready_eventually p t
  have onset : keyStart (axis r) j * t = m * interval p := by
    change 1/2 * t = _
    rw [eq]; ring
  have pos := a.width_pos (axis r)
  have wp : a.width (axis r) < p.val := by
    have := (a.twice_width (axis r)).trans c.strong
    omega
  obtain ⟨u,v,disp⟩ := c.low_displace eq (pos.trans_le wm) wp wm div j.val k
  apply hit gift ht hk onset _ _ _ disp
  refine c.digit_zero ?_ (Ideal.mul_mem_left _ _ (c.tone_bound _))
  refine (deadline_low (i:=axis r) rfl _ _ _).trans ?_
  rw [eq,Nat.cast_add,Nat.cast_one]; exact le_of_eq (by ring)

end Low
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma
