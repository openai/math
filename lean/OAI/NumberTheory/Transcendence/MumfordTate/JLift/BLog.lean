module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PMTSpec
public import OAI.NumberTheory.Transcendence.Deep.RootSeq
import OAI.NumberTheory.Transcendence.Shared.PadicMod
import OAI.NumberTheory.Transcendence.Deep.Vertical.BTWindow
import Mathlib.RingTheory.DividedPowers.RatAlgebra

/-!
# Log period: existence and Kummer transformation

The actual logarithm in B_dR^+, and compatibility on the nose with
the Tate period of the crystalline theory in this library.
The logarithm here is always around 1 / in the first filtration.
We also produce the continuous Kummer cocycle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open Arith.Local

variable {p : ℕ} [Fact p.Prime]

local notation "O" => integers ℂ_[p]

namespace BPosLog

/-- Finite logarithm in a rational algebra (argument near 1). -/
def approx {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) : R :=
  ∑ i ∈ Finset.range n, ((-1:ℚ)^(i+1)/i) • (x-1)^i

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

lemma map_approx (f : R →+* S) (n : ℕ) (x) :
    f (approx n x) = approx n (f x) := by
  simp [approx, Algebra.smul_def]

lemma approx_equal {x : R} {m n : ℕ} (h : (x-1)^m = 0) (hle : m ≤ n) :
    approx n x = approx m x := by
  symm
  refine Finset.sum_subset (Finset.range_mono hle) fun i _ hi => ?_
  rw [pow_eq_zero_of_le (not_lt.mp (mt Finset.mem_range.mpr hi)) h, smul_zero]

open DividedPowers.RatAlgebra in
lemma approx_mul {x y : R} {n : ℕ} (I : Ideal R) (hx : x-1 ∈ I) (hy : y-1 ∈ I)
    (h : ∀ z ∈ I, z^n = 0) :
    approx n (x*y) = approx n x + approx n y := by
  cases n with
  | zero => simp [approx]
  | succ n =>
    classical
    let d := dividedPowers I
    have eq {z} (hz : z-1 ∈ I) : approx (n+1) z = pmLog d n (z-1) :=
      by simpa only [approx, RingHom.id_apply] using (pmLog_rational (RingHom.id R) d hz n).symm
    have hz : x*y-1 ∈ I := by
      rw [show x*y-1 = x*(y-1) + (x-1) by ring]
      exact I.add_mem (Ideal.mul_mem_left I _ hy) hx
    rw [eq hz, eq hx, eq hy, ← pmLog_mul d n hx hy]
    · simp
    intro m hm z hz
    rw [dpow_eq_inv_fact_smul I d hz, pow_eq_zero_of_le hm (h z hz), smul_zero]

lemma bt_pow (n : ℕ) (x : BT p O n) (hx : x ∈ BT.fil p O n 1) : x^n = 0 := by
  have h (k : ℕ) : x^k ∈ BT.fil p O n k := by
    induction k with
    | zero => exact BT.mem_zero _
    | succ k ih => rw [pow_succ]; exact BT.mul_fil ih hx
  exact (BT.mem_fil_end le_rfl _).mp (h n)

variable {x y : BDPlus p}

lemma proj_mem (hx : BDPlus.θ p x = 1) (n : ℕ) :
    BPos.proj n x - 1 ∈ BT.fil p O n 1 := by
  rw [← map_one (BPos.proj n (p := p) (R := O)), ← map_sub]
  apply BPos.proj_fil
  rw [← BD.inc_fil_nat, Int.ofNat_one, BD.inc_fil_one, map_sub, hx, map_one, sub_self]

lemma exists_log (hx : BDPlus.θ p x = 1) :
    ∃ z, ∀ n, BPos.proj n z = approx n (BPos.proj n x) := by
  apply BPos.proj_limit
  intro n
  rw [show ∀ h a, BT.lower (p := p) (R := O) (L := (n+1:ℕ)) (L' := n) h
      (approx (n+1) a) = approx (n+1) (BT.lower h a) from
        fun h _ => map_approx (BT.lower h).toRingHom _ _,
    BPos.lower_proj]
  exact approx_equal (bt_pow _ _ (proj_mem hx n)) (Nat.le_succ _)

open Classical in
def log (x : BDPlus p) : BDPlus p :=
  if h : BDPlus.θ p x = 1 then (exists_log h).choose else 0

lemma proj_log (hx : BDPlus.θ p x = 1) (n : ℕ) :
    BPos.proj n (log x) = approx n (BPos.proj n x) := by
  rw [log, dite_eq_left hx]
  exact (exists_log hx).choose_spec n

lemma log_mul (hx : BDPlus.θ p x = 1) (hy : BDPlus.θ p y = 1) :
    log (x*y) = log x + log y := by
  refine BPos.proj_ext fun n => ?_
  rw [proj_log (by rw [map_mul, hx, hy, one_mul]), map_mul, map_add, proj_log hx, proj_log hy]
  exact approx_mul _ (proj_mem hx _) (proj_mem hy _) (bt_pow n)

lemma act_log (g : GQp p) (hx : BDPlus.θ p x = 1) :
    BDPlus.act g (log x) = log (BDPlus.act g x) := by
  refine BPos.proj_ext fun n => ?_
  rw [proj_log (by rw [BDPlus.θ_act, hx, smul_one])]
  rw [BDPlus.act_def, BDPlus.act_def, ← BPos.map_proj, ← BPos.map_proj, proj_log hx]
  exact map_approx (BT.map _ _ _).toRingHom _ _

lemma BD_approx_succ (a : BD p) (n : ℕ) :
    approx (n+1) a =
      ∑ i ∈ Finset.range n, (-1:BD p)^i * (a-1)^(i+1) / (i+1) := by
  rw [approx, Finset.sum_range_succ']
  simp only [Nat.cast_zero, div_zero, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_div₀, map_pow, map_neg, map_one, map_natCast, Nat.cast_add,
    Nat.cast_one, pow_succ, pow_succ]
  ring

lemma inc_log (hx : BDPlus.θ p x = 1) (n : ℕ) :
    BD.inc p (log x) - approx n (BD.inc p x) ∈ BD.fil p n := by
  have h : BD.inc p (approx n x) = approx n (BD.inc p x) := map_approx (BD.inc p).toRingHom n x
  rw [← h, ← map_sub, BD.inc_fil_nat, ← BPos.proj_eq, proj_log hx]
  exact (map_approx (BPos.proj n).toRingHom _ _).symm

def teich (v : RootSeq p O) : BDPlus p :=
  BPos.of (Ainf.teich v.tilt)

lemma θ_teich (v : RootSeq p O) : BDPlus.θ p (teich v) = v.z 0 := by
  rw [teich, BDPlus.θ_def, BPos.theta_of, RootSeq.θ_tilt, PA.fieldIso_of_of]

lemma teich_mul (v w : RootSeq p O) : teich (v*w) = teich v * teich w := by
  rw [teich, teich, teich, RootSeq.tilt_mul, map_mul, map_mul]

lemma act_teich (v : RootSeq p O) (g : GQp p) :
    BDPlus.act g (teich v) = teich (v.map (galInt g)) := by
  rw [BDPlus.act_def, teich, teich, BPos.map_of, Ainf.map_teich, RootSeq.map_tilt]

lemma θ_teich_cyclo (e : Cyclo p O) : BDPlus.θ p (teich e.seq) = 1 := by
  rw [θ_teich, Cyclo.seq_z, e.start]; rfl

lemma log_teich_cyclo (e : Cyclo p O) : log (teich e.seq) = BPos.t e := by
  refine BPos.proj_ext fun n => ?_
  cases n with
  | zero =>
    exact sub_eq_zero.mp ((BT.mem_fil_end le_rfl _).mp (BT.mem_zero _))
  | succ n =>
    rw [proj_log (θ_teich_cyclo _), BPos.proj_t, BT.t_rational, teich, BPos.proj_of,
      Ainf.ε_def, Tilt.shift_zero, approx]
    rfl

/-- Given a sequence of roots of unity (not necessarily primitive), write
it as a p-adic exponent, also computing its period. -/
lemma teich_mu (e : Cyclo p O) (v : RootSeq p O) (hv : v.z 0 = 1) :
    ∃ c : ℤ_[p], (∀ n, v.z n = e.z n ^ (PadicInt.toZModPow n c).val) ∧
      log (teich v) = algebraMap ℤ_[p] _ c * BPos.t e := by
  have hp : (p : O) ≠ 0 := FontaineBase.regular.ne_zero
  have he := e.primitive_of_ne hp
  have aux (w : RootSeq p O) (hw : w.z 0 = 1)
      (hw' : ∑ i ∈ Finset.range p, w.z 1 ^ i = 0) :
      ∃ c : ℤ_[p], (∀ n, w.z n = e.z n ^ (PadicInt.toZModPow n c).val) ∧
        log (teich w) = algebraMap ℤ_[p] _ c * BPos.t e := by
    let d : Cyclo p O := ⟨w.z, hw, w.compat, hw'⟩
    obtain ⟨c, hc⟩ := Cyclo.exists_exponent hp e d
    exact ⟨c, hc, (log_teich_cyclo d).trans (BPos.t_zpow _ _ _ hc)⟩
  by_cases h : v.z 1 = 1
  · obtain ⟨c, hc, heq⟩ := aux (v*e.seq) (by simp [hv, e.start])
      (by simpa [h] using e.primitive)
    refine ⟨c-1, fun n => ?_, ?_⟩
    · apply mul_right_cancel₀ ((he n).ne_zero (NeZero.ne _))
      rw [← pow_succ, show v.z n * e.z n = _ from hc n]
      refine pow_eq_pow_of_modEq ?_ (e.pow_root n)
      rw [← ZMod.natCast_eq_natCast_iff]
      simp
    · rw [teich_mul, log_mul (by rw [θ_teich, hv]; rfl) (θ_teich_cyclo _),
        log_teich_cyclo] at heq
      rw [map_sub, map_one, sub_mul, one_mul, ← heq, add_sub_cancel_right]
  · apply aux v hv
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [geom_sum_mul, v.compat 0, hv, sub_self, zero_mul]

end BPosLog
namespace PRoots

instance : Nonempty (PRoots p) := by
  obtain ⟨v, hv⟩ := RootSeq.exists_field p (p : ℂ_[p])
  let w := v.restrict O (by rw [hv]; exact natCast_mem _ _)
  exact ⟨⟨w.z, Subtype.ext (hv.trans (map_natCast (SubringClass.subtype O) _).symm),
    w.compat⟩⟩

variable (r : PRoots p)

def seq : RootSeq p O := ⟨r.z, r.compat⟩

lemma seq_z (n) : r.seq.z n = r.z n := rfl

lemma z_ne (n : ℕ) : r.z n ≠ 0 := by
  intro hz
  have h := r.seq.z_pow n
  rw [seq_z, hz, zero_pow (NeZero.ne _), seq_z, start] at h
  exact FontaineBase.regular.ne_zero h.symm

def act (g : GQp p) : PRoots p where
  z := (r.seq.map (galInt g)).z
  start := by rw [RootSeq.map_z, seq_z, start, map_natCast]
  compat := (r.seq.map _).compat

lemma act_seq (g : GQp p) : (r.act g).seq = r.seq.map (galInt g) := rfl

open BPosLog

/-- [p♭]/p. -/
def bracket : BDPlus p :=
  teich r.seq * algebraMap ℚ_[p] _ (p:ℚ_[p])⁻¹

lemma θ_bracket : BDPlus.θ p r.bracket = 1 := by
  rw [bracket, map_mul, θ_teich, seq_z, start, AlgHom.map_algebraMap, map_inv₀, map_natCast]
  rw [show ((p:O):ℂ_[p]) = p from map_natCast (SubringClass.subtype O) _, mul_inv_cancel₀
    (NeZero.ne _)]

lemma act_bracket (g : GQp p) :
    BDPlus.act g r.bracket = (r.act g).bracket := by
  rw [bracket, bracket, map_mul, act_teich, AlgEquiv.commutes, act_seq]

lemma param_eq : r.param = BD.inc p r.bracket - 1 := by
  rw [param, BT.toBD_def, BT.pos_of, bracket, map_mul, AlgHom.map_algebraMap, map_inv₀,
    map_natCast, div_eq_mul_inv]
  rfl

lemma param_fil : r.param ∈ BD.fil p 1 := by
  rw [param_eq, ← map_one (BD.inc p), ← map_sub, BD.inc_fil_one, map_sub, θ_bracket,
    map_one, sub_self]

/-- Log([p♭]/p). -/
def log : BD p := BD.inc p (BPosLog.log r.bracket)

lemma act_log (g : GQp p) : BD.act g r.log = (r.act g).log := by
  rw [log, log, BD.act_inc, BPosLog.act_log _ r.θ_bracket, act_bracket]

lemma isLog : r.IsLog r.log := by
  intro n
  rw [param_eq, ← BD_approx_succ]
  simpa only [log, Nat.cast_add, Nat.cast_one] using inc_log r.θ_bracket (n+1)

lemma log_fil : r.log ∈ BD.fil p 1 := by
  simpa using r.isLog 0

lemma isLog_iff (x : BD p) : r.IsLog x ↔ x = r.log := by
  refine ⟨fun h => sub_eq_zero.mp (BD.sep ?_), fun h => h ▸ r.isLog⟩
  intro i
  have a := h i.toNat
  have b := r.isLog i.toNat
  apply BD.fil_anti p (show i ≤ (i.toNat:ℤ)+1 by omega)
  simpa only [sub_sub_sub_cancel_right] using sub_mem a b

lemma log_mem : r.log ∈ BS p :=
  (show Algebra.adjoin ℚ_[p] {x : BD p | ∃ s : PRoots p, s.IsLog x} ≤ BS p
    from le_sup_right) (Algebra.subset_adjoin ⟨_, r.isLog⟩)

lemma seq_change (s : PRoots p) :
    ∃ v : RootSeq p O, v.z 0 = 1 ∧ s.seq = v*r.seq := by
  let rr := r.seq.map (SubringClass.subtype O)
  let ss := s.seq.map (SubringClass.subtype O)
  let w := ss * rr⁻¹
  have hz : w.z 0 = 1 := by
    simp only [w, ss, rr, RootSeq.mul_z, RootSeq.inv_z, RootSeq.map_z, seq_z, start, map_natCast]
    exact mul_inv_cancel₀ (NeZero.ne _)
  let v := w.restrict O (hz.symm ▸ one_mem O)
  refine ⟨v, Subtype.ext hz, RootSeq.ext fun n => Subtype.ext ?_⟩
  change ss.z n = ss.z n * (rr.z n)⁻¹ * rr.z n
  rw [mul_assoc, inv_mul_cancel₀, mul_one]
  exact fun h => r.z_ne n (Subtype.ext h)

lemma log_change (s : PRoots p) (e : Cyclo p O) :
    ∃ c : ℤ_[p],
      (∀ n, s.z n = e.z n ^ (PadicInt.toZModPow n c).val * r.z n) ∧
      s.log = r.log + algebraMap ℤ_[p] _ c * BD.t e := by
  obtain ⟨v, h0, hv⟩ := r.seq_change s
  obtain ⟨c, hc, hl⟩ := teich_mu e v h0
  refine ⟨c, fun n => ?_, ?_⟩
  · rw [← seq_z, hv, RootSeq.mul_z, hc, seq_z]
  · have hb : s.bracket = teich v * r.bracket := by
      rw [bracket, bracket, hv, teich_mul, mul_assoc]
    rw [log, log, hb, log_mul (by rw [θ_teich, h0]; rfl) r.θ_bracket, hl, map_add,
      map_mul, AlgHom.map_algebraMap, BD.inc_t, add_comm]

lemma exists_kummer (e : Cyclo p O) :
    ∃ κ : GQp p → ℤ_[p], KummerLaw p e r κ ∧
      ∀ g, BD.act g r.log = r.log + algebraMap ℤ_[p] _ (κ g) * BD.t e := by
  choose κ h h' using fun g => r.log_change (r.act g) e
  exact ⟨κ, h, fun g => (r.act_log g).trans (h' g)⟩

end PRoots

lemma KummerLaw.continuous {e : Cyclo p O} {r : PRoots p} {κ}
    (h : KummerLaw p e r κ) : Continuous κ := by
  let pow (n : ℕ) (a : ZMod (p^n)) := e.z n ^ a.val * r.z n
  have hc : Continuous (fun a : ℤ_[p] => fun n => pow n (PadicInt.toZModPow n a)) :=
    continuous_pi fun n =>
      (continuous_of_discreteTopology (f := pow n)).comp (PadicInt.continuous_toZModPow n)
  rw [(hc.isClosedEmbedding ?_).isEmbedding.continuous_iff]
  · exact continuous_pi fun n =>
      (continuous_id.smul (continuous_const (y := r.z n))).congr fun g => by
        change g • r.z n = _
        rw [← galInt_apply]
        exact h g n
  · intro a b h
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    apply ZMod.val_injective
    exact (e.primitive_of_ne FontaineBase.regular.ne_zero n).pow_inj
      (ZMod.val_lt _) (ZMod.val_lt _) (mul_right_cancel₀ (r.z_ne n) (congrFun h n))

end OAI.NumberTheory.Transcendence.Deep
