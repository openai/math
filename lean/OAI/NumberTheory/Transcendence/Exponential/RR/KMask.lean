module

public import OAI.NumberTheory.Transcendence.Exponential.RR.KGlue
public import OAI.NumberTheory.Transcendence.Exponential.RR.KStatement
public import OAI.NumberTheory.Transcendence.Curves.RCost.LiftKit
import OAI.NumberTheory.Transcendence.Curves.Taylor.Change
import OAI.NumberTheory.Transcendence.Curves.Cover.Frame

/-!
# Gluing reduced idempotents, Part II: masks on branches
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.RR.K

open Curves


open Polynomial LaurentSeries IsUltrametricDist

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {L : Line k}
  {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
  {B : Lab L Ω} {Y : Cover L}

variable [Cover.SpectralKit]

local notation "I" => algebraMap k[X] Y

namespace Test

variable (t : Test B Y)

abbrev evalY (p : t.Br) : Y →+* Ω := B.σ.comp p.val.toRingHom

omit [IsAlgClosed k]

section
omit [CharZero k] [IsUltrametricDist Ω] [IsAlgClosed Ω] [Cover.SpectralKit]
theorem poly (p : t.Br) (P) :
    p.val (I P) = t.sub P := by
  rw [IsScalarTower.algebraMap_apply k[X] L.R Y, Cover.Branch.algebraMap_apply]; rfl

lemma eval_poly (p : t.Br) (P) : t.evalY p (I P) = P.eval₂ B.i t.w := by
  rw [evalY, RingHom.comp_apply, Sol.coe_toRingHom, t.poly, t.eval]

end

lemma spectral {x : Y} (hx : x ∈ Y.reg) {M} (hm : 0 ≤ M) :
    Y.spectral B.i x ≤ M ↔ ∀ p, ‖t.evalY p x‖ ≤ M := by
  let q (p : t.Br) : Y.Fiber B.i t.w :=
    ⟨⟨t.evalY p, fun a => congrArg B.σ (p.val.commutes a)⟩,
      congrArg B.σ p.property⟩
  have hw : IsUnit (L.d.eval₂ B.i t.w) :=
    isUnit_iff_ne_zero.mpr ((t.gauss.eval_injective.ne L.ne).trans_eq
      (map_zero (eval₂RingHom B.i t.w)))
  have hq := (t.uw.isSplitting.map B.σ q hw (fun _ _ => rfl)).bijective
  rw [Cover.SpectralKit.gauss t.gauss hx hm, hq.2.forall]
  rfl

lemma le (p : t.Br) {x : Y} (hx : x ∈ Y.reg) :
    ‖t.evalY p x‖ ≤ Y.spectral B.i x :=
  (t.spectral hx (Cover.spectral_nonneg ..)).mp le_rfl p

lemma bounded_Y (ht : Tame Y B.i) (p : t.Br) {x : Y} (hx : x ∈ Y.reg) :
    LaurentBounded B.v (p.val x) :=
  ⟨_, fun j => (B.gauss.norm_C _).symm.le.trans
    (puiseux t.gauss B.good ht t.clean t.uw p hx j)⟩

end Test

/-- An estimate to be bootstrapped to arbitrary precision. -/
def Approx (m : (t : Test B Y) → t.Br → k⸨X⸩) (θ : ℝ) : Prop :=
  ∃ (P : k[X]) (x : Y), Comb L B.i P ∧ x ∈ Y.reg ∧
    ∀ t p, ‖t.evalY p x - t.evalY p (I P) * B.σ (m t p)‖ ≤ θ

namespace Mask

variable {m : (t : Test B Y) → t.Br → k⸨X⸩}

lemma trace (ht : Tame Y B.i) (hm : ∀ t p, m t p = 0 ∨ m t p = 1)
    (h : ∀ ε : ℝ, 0 < ε → Approx m ε)
    (y : Y) (hy : y ∈ Y.reg) :
    ∃ Q : k[X], ∀ t, t.sub Q = ∑ p, m t p * p.val y := by
  refine glue _ (fun t => ?_) (fun t a ha => ?_) (fun ε hε => ?_)
  · apply (Gauss.boundedLaurent B.v B.ultra).sum_mem
    intro p _
    rcases hm t p with e|e
    · rw [e,zero_mul]; exact (Gauss.boundedLaurent B.v B.ultra).zero_mem
    · rw [e,one_mul]; exact t.bounded_Y ht p hy
  · apply hasOrder_sum
    intro p _
    rcases hm t p with e|e
    · rw [e,zero_mul]; exact hasOrder_zero _
    rw [e,one_mul]
    cases t
    cases ha
    exact Cover.Branch.hasOrder_some p hy
  · have hs := Cover.spectral_nonneg Y B.i y
    have hs' : 0 < Y.spectral B.i y + 1 := by positivity
    obtain ⟨P,x,hP,hx,hpx⟩ := h (ε/(Y.spectral B.i y + 1)) (by positivity)
    refine ⟨P,Y.tracePoly (x*y),hP,fun t => ?_⟩
    have he : t.sub (Y.tracePoly (x*y)) = ∑ p : t.Br, p.val (x*y) := by
      rw [Test.sub, RingHom.comp_apply, Y.frame.algebraMap_tracePoly (Y.reg.mul_mem hx hy)]
      exact t.uw.isSplitting.trace _
    rw [he, Finset.mul_sum, ← Finset.sum_sub_distrib, map_sum]
    refine norm_sum_le_of_forall_le_of_nonneg hε.le (fun p _ => ?_)
    rw [map_mul, ← t.poly p, ← mul_assoc, ← sub_mul,
      map_mul, norm_mul, map_sub, map_mul]
    exact (mul_le_mul (hpx t p) ((t.le p hy).trans (le_add_of_nonneg_right zero_le_one))
      (norm_nonneg _) (by positivity)).trans (div_mul_cancel₀ _ hs'.ne').le

lemma uniform (ht : Tame Y B.i) (hc : Cohesive Y)
    (hm : ∀ t p, m t p = 0 ∨ m t p = 1)
    (h : ∀ ε : ℝ, 0 < ε → Approx m ε) :
    (∀ t p, m t p = 0) ∨ (∀ t p, m t p = 1) := by
  classical
  let b := Y.frame.toBasis
  choose Q hQ using (fun i => trace ht hm h (b i) (Y.frame.mem_reg i))
  let x := ∑ i, I (Q i) * Y.traceDual b i
  have hx (t) (p : Test.Br t) : p.val x = m t p := by
    have dot (q : t.Br) : ∑ i, q.val (b i) * p.val (Y.traceDual b i) =
        if q = p then 1 else 0 := t.uw.isSplitting.dot b q p
    unfold x
    simp only [map_sum,map_mul,t.poly,hQ,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, dot]
  have eid : x * x = x := by
    obtain ⟨t,_⟩ := Test.exists_eq (Y := Y) B.good.clean_none
    refine t.uw.ext fun p => ?_
    rw [map_mul,hx t p]
    rcases hm t p with h|h <;> simp [h]
  rcases hc x eid with hz|ho
  · exact Or.inl fun t p => by rw [← hx, hz, map_zero]
  · exact Or.inr fun t p => by rw [← hx, ho, map_one]

omit [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω] [Cover.SpectralKit]

lemma improve (hm : ∀ t p, m t p = 0 ∨ m t p = 1)
    {θ} (hθ : θ ≤ (1:ℝ)) (h : Approx m θ) :
    Approx m (θ^2) := by
  obtain ⟨P,x,c,r,hx⟩ := h
  have rp := Y.reg.algebraMap_mem P
  refine ⟨P*P*P, x*x*(I P+((I P-x)+(I P-x))), (c.mul c).mul c,
    Y.reg.mul_mem (Y.reg.mul_mem r r) (Y.reg.add_mem rp (Y.reg.add_mem
      (Y.reg.sub_mem rp r) (Y.reg.sub_mem rp r))), fun t p => ?_⟩
  have hu : ‖t.evalY p (I P)‖ = 1 := by rw [t.eval_poly]; exact c.unit t.gauss
  specialize hx t p
  simp only [map_mul,map_add,map_sub]
  generalize t.evalY p x = a at hx ⊢
  generalize t.evalY p (I P) = b at hu hx ⊢
  have small (u v : Ω) (hu' : ‖u‖ ≤ θ) (hv : ‖v‖ ≤ 1) :
      ‖u*u*(b+(v+v))‖ ≤ θ^2 := by
    rw [norm_mul,norm_mul,← sq]
    exact (mul_le_of_le_one_right (sq_nonneg _)
      ((norm_add_le_max ..).trans (max_le hu.le
        ((norm_add_le_max ..).trans (max_le hv hv))))).trans
      (pow_le_pow_left₀ (norm_nonneg _) hu' _)
  rcases hm t p with e|e
  · rw [e,map_zero,mul_zero,sub_zero] at hx ⊢
    exact small _ _ hx ((norm_sub_le_max ..).trans (max_le hu.le (hx.trans hθ)))
  · rw [e,map_one,mul_one] at hx ⊢
    rw [norm_sub_rev,
      show b*b*b - _ = (a-b)*(a-b)*(b+(a+a)) by ring]
    exact small _ _ hx (ultra_disk hu.le (hx.trans hθ))

lemma improve_all (hm : ∀ t p, m t p = 0 ∨ m t p = 1)
    {θ} (hn : 0 ≤ θ) (hθ : θ < (1:ℝ)) (h : Approx m θ)
    (ε : ℝ) (hε : 0 < ε) : Approx m ε := by
  have hall (n : ℕ) : Approx m (θ^(2^n : ℕ)) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ, pow_mul]; exact improve hm (pow_le_one₀ hn hθ.le) ih
  obtain ⟨n,hlt⟩ := exists_pow_lt_of_lt_one hε hθ
  obtain ⟨P,x,c,r,hx⟩ := hall n
  exact ⟨P,x,c,r,fun t p => (hx t p).trans
    ((pow_le_pow_of_le_one hn hθ.le (Nat.lt_two_pow_self.le)).trans hlt.le)⟩

end Mask

omit [IsAlgClosed Ω] [Cover.SpectralKit] in
lemma split_two {a b : Ω} (unit : ‖b‖ = 1) {θ : ℝ}
    (h : ‖a * (a-b)‖ ≤ θ) :
    (‖a‖ ≤ θ ∧ ‖a‖ < 1) ∨ (‖a-b‖ ≤ θ ∧ ¬ ‖a‖ < 1) := by
  rw [norm_mul] at h
  by_cases hs : ‖a‖ < 1
  · have hle : 1 ≤ max ‖a‖ ‖a-b‖ := by
      simpa [unit] using norm_sub_le_max a (a-b)
    exact .inl ⟨(le_mul_of_one_le_right (norm_nonneg _) ((le_max_iff.mp hle).resolve_left
      hs.not_ge)).trans h, hs⟩
  · exact .inr ⟨(le_mul_of_one_le_left (norm_nonneg _) (not_lt.mp hs)).trans h, hs⟩

lemma dichotomy (ht : Tame Y B.i) (hc : Cohesive Y)
    {x} (hx : x ∈ Y.reg) {P} (hp : Comb L B.i P)
    (h : Y.spectral B.i (x * (x - I P)) < 1) :
    Y.spectral B.i x < 1 ∨ Y.spectral B.i (x - I P) < 1 := by
  let θ := Y.spectral B.i (x * (x - I P))
  have hn : 0 ≤ θ := Cover.spectral_nonneg ..
  have hy := Y.reg.sub_mem hx (Y.reg.algebraMap_mem P)
  let m : (t : Test B Y) → t.Br → k⸨X⸩ := fun t p =>
    if ‖t.evalY p x‖ < 1 then 0 else 1
  have hm (t) (p) : m t p = 0 ∨ m t p = 1 := by unfold m; split <;> simp
  have hh (t : Test B Y) (p) :
      ‖t.evalY p x - t.evalY p (I P) * B.σ (m t p)‖ ≤ θ := by
    have hb : ‖t.evalY p (I P)‖ = 1 := by rw [t.eval_poly]; exact hp.unit t.gauss
    have he := t.le p (Y.reg.mul_mem hx hy)
    rw [map_mul,map_sub] at he
    rcases split_two hb he with ⟨e,he⟩|⟨e,he⟩ <;>
      simpa only [m,he,ite_true,ite_false,map_zero,mul_zero,sub_zero,map_one,mul_one]
  obtain ⟨t,_⟩ := Test.exists_eq (Y := Y) B.good.clean_none
  rcases Mask.uniform ht hc hm (Mask.improve_all hm hn h ⟨P,x,hp,hx,hh⟩) with h' | h'
  · exact .inl (((t.spectral hx hn).mpr (fun p => by simpa [h'] using hh t p)).trans_lt h)
  · exact .inr (((t.spectral hy hn).mpr (fun p => by simpa [h'] using hh t p)).trans_lt h)

namespace Test

variable (t : Test B Y)

omit [IsAlgClosed k] in
lemma spectral_lt {x : Y} (hx : x ∈ Y.reg) (h : ∀ p, ‖t.evalY p x‖ < 1) :
    Y.spectral B.i x < 1 := by
  cases isEmpty_or_nonempty t.Br with
  | inl e => exact ((t.spectral hx (le_refl (0:ℝ))).mpr isEmptyElim).trans_lt zero_lt_one
  | inr e =>
    obtain ⟨p,-,hp⟩ := Finset.exists_max_image Finset.univ (fun p => ‖t.evalY p x‖)
      Finset.univ_nonempty
    exact ((t.spectral hx (norm_nonneg _)).mpr (fun q => hp q (Finset.mem_univ _))).trans_lt (h p)

abbrev ringW : k[X] →+* Ω := eval₂RingHom B.i t.w

omit [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω] [Cover.SpectralKit] in
lemma rel {x} (hx : x ∈ Y.reg) :
    ∃ (P : Polynomial k[X]) (n : ℕ), aeval x P = 0 ∧
      (∀ i, ‖t.ringW (P.coeff i)‖ ≤ 1) ∧ ‖t.ringW (P.coeff n)‖ = 1 := by
  obtain ⟨P,hm,hv⟩ := (Cover.mem_reg _).mp hx
  obtain ⟨n,-,h⟩ := Finset.exists_max_image (Finset.range (P.natDegree+1))
    (fun i => ‖t.ringW (P.coeff i)‖) (by simp)
  have high := h P.natDegree (by simp)
  rw [hm.coeff_natDegree, map_one,norm_one] at high
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm (Gauss.pullAbs B.i) 1 (P.coeff n)
  let c := (P.coeff n).coeff i
  have e : ‖t.ringW (P.coeff n)‖ = ‖B.i c‖ := by
    rw [one_pow,mul_one] at hi
    exact (t.gauss.norm_eval _ (Gauss.pullAbs B.i) (fun _ => rfl)).trans hi
  have cpos : 0 < ‖B.i c‖ := zero_lt_one.trans_le (high.trans_eq e)
  let R := C (C c⁻¹) * P
  have hr (j : ℕ) : ‖t.ringW (R.coeff j)‖ = ‖B.i c‖⁻¹ * ‖t.ringW (P.coeff j)‖ := by
    rw [coeff_C_mul, map_mul, norm_mul,
      show t.ringW (C c⁻¹) = B.i c⁻¹ from eval₂_C .., map_inv₀, norm_inv]
  refine ⟨R,n,?_,fun j => ?_,by rw [hr,e,inv_mul_cancel₀ cpos.ne']⟩
  · rw [map_mul,show aeval x P = 0 from hv,mul_zero]
  · rw [hr, inv_mul_le_one₀ cpos]
    by_cases hj : j ∈ Finset.range (P.natDegree+1)
    · exact (h _ hj).trans_eq e
    · rw [Finset.mem_range] at hj
      rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, norm_zero]
      exact cpos.le

omit [CharZero k] [IsAlgClosed Ω] [Cover.SpectralKit] in
lemma quotient_approx {x} (hx : x ∈ Y.reg) (hs : ∀ p, ‖t.evalY p x‖ ≤ 1) :
    ∃ P y, Comb L B.i P ∧ y ∈ Y.reg ∧ (∀ p, ‖t.evalY p y‖ ≤ 1) ∧
      ∀ p, ‖t.evalY p x‖ = 1 → ‖t.evalY p (I P - y * x)‖ < 1 := by
  obtain ⟨R,n,e,b,c⟩ := t.rel hx
  have h (p) (_ : ‖t.evalY p x‖ = 1) : ‖t.evalY p (aeval x R)‖ < 1 := by simp [e]
  clear e
  induction n using Nat.strong_induction_on generalizing R with
  | h n ih =>
    have bb (i) : ‖t.ringW (R.divX.coeff i)‖ ≤ 1 := by rw [coeff_divX]; exact b _
    have id : aeval x R.divX * x + I (R.coeff 0) = aeval x R := by
      rw [← aeval_C (x := x)]
      exact (by simpa only [map_add,map_mul,aeval_X]
        using congrArg (aeval x) (divX_mul_X_add R))
    rcases (b 0).lt_or_eq with lt|eq
    · cases n with
      | zero => exact absurd c lt.ne
      | succ n =>
        refine ih n (by omega) R.divX bb (by rw [coeff_divX]; exact c) ?_
        intro p unit
        rw [← mul_one ‖_‖, ← unit, ← norm_mul, ← map_mul, unit, eq_sub_of_add_eq id, map_sub]
        exact (norm_sub_le_max ..).trans_lt (max_lt (h p unit)
          (by rw [t.eval_poly]; exact lt))
    · obtain ⟨P,cP,eP⟩ := Comb.approx B.good t.gauss _ eq
      refine ⟨P, -(aeval x R.divX), cP, ?_, ?_, ?_⟩
      · rw [aeval_def, eval₂_eq_sum_range]
        exact Y.reg.neg_mem (Y.reg.sum_mem (fun _ _ => Y.reg.mul_mem
          (Y.reg.algebraMap_mem _) (Y.reg.pow_mem hx _)))
      · intro p
        rw [map_neg,norm_neg,aeval_def,eval₂_eq_sum_range,map_sum]
        refine norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun i _ => ?_)
        rw [map_mul,map_pow,norm_mul,norm_pow,t.eval_poly]
        exact (mul_le_of_le_one_left (by positivity) (bb _)).trans (pow_le_one₀ (norm_nonneg _) (hs p))
      · intro p unit
        rw [neg_mul, sub_neg_eq_add, eq_sub_of_add_eq id,
          ← add_sub_assoc, add_sub_right_comm, map_add]
        exact (norm_add_le_max ..).trans_lt (max_lt
          (by rw [map_sub,t.eval_poly,t.eval_poly,norm_sub_rev]; exact eP)
          (h p unit))

end Test

theorem approx_inverse (ht : Tame Y B.i) (hc : Cohesive Y)
    {x} (hx : x ∈ Y.reg) (hs : Y.spectral B.i x = 1) :
    ∃ P y, Comb L B.i P ∧ y ∈ Y.reg ∧ Y.spectral B.i y ≤ 1 ∧
      Y.spectral B.i (I P - y * x) < 1 := by
  obtain ⟨t,_⟩ := Test.exists_eq (Y := Y) B.good.clean_none
  have hx' := (t.spectral hx zero_le_one).mp hs.le
  obtain ⟨P,y,c,r,hy,h⟩ := t.quotient_approx hx hx'
  let z := I P - y * x
  have rP := Y.reg.algebraMap_mem P
  have rz := Y.reg.sub_mem rP (Y.reg.mul_mem r hx)
  have diff := Y.reg.sub_mem rz rP
  have unit (p) : ‖t.evalY p (I P)‖ = 1 := by rw [t.eval_poly]; exact c.unit t.gauss
  have bd (p) : ‖t.evalY p (z-I P)‖ ≤ ‖t.evalY p x‖ := by
    rw [show z-I P = -(y*x) by dsimp [z]; ring, map_neg, norm_neg, map_mul,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hy p)
  have hz : Y.spectral B.i (z * (z - I P)) < 1 := by
    refine t.spectral_lt (Y.reg.mul_mem rz diff) (fun p => ?_)
    rw [map_mul,norm_mul]
    rcases (hx' p).eq_or_lt with eq|lt
    · exact (mul_le_of_le_one_right (norm_nonneg _) ((bd p).trans eq.le)).trans_lt (h p eq)
    · have s := (bd p).trans_lt lt
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (ultra_disk (unit p).le (by rw [← map_sub]; exact s.le))).trans_lt s
  refine ⟨P,y,c,r,(t.spectral r zero_le_one).mpr hy,
    (dichotomy ht hc rz c hz).resolve_right (fun bad => hs.not_lt ?_)⟩
  refine t.spectral_lt hx (fun p => (hx' p).lt_of_ne fun eq => ?_)
  have lt := (t.le p diff).trans_lt bad
  rw [map_sub] at lt
  have hd := h p eq
  have lt' := (norm_sub_le_max ..).trans_lt (max_lt hd lt)
  rw [sub_sub_cancel,unit] at lt'
  exact lt_irrefl _ lt'

variable {a : k}

omit [IsAlgClosed k] in
lemma jet_bound (ht : Tame Y B.i) (ha : Ordinary L B.i a)
    {x} (hx : x ∈ Y.reg) (p : Y.Fiber (.id k) a) (j : ℕ) :
    ‖B.i (PowerSeries.coeff j (Y.taylor p.val x))‖ ≤ Y.spectral B.i x := by
  have hd := B.good.disk ha.small (by rw [eval₂_at_apply]; exact ha.unit)
  obtain ⟨g,hg,u⟩ := ht
  rw [map_natCast] at u
  have bd := Cover.SpectralKit.diskFinite Y B.i hg zero_lt_one hd
  rw [u,one_pow,one_mul] at bd
  rw [← PowerSeries.coeff_map, ← Y.taylor_map]
  simpa only [one_pow,mul_one] using bd.cauchy (Cover.spectral_nonneg Y B.i x)
    (fun q hq => Cover.le_spectral hx q (ultra_disk ha.small hq.le))
    ⟨Sol.map p.val B.i,congrArg B.i p.property⟩ j

omit [Cover.SpectralKit] [IsAlgClosed Ω] in
lemma ultra_sum_lt {J : Type} [Nonempty J] {f : J → Ω} {c} {s : Finset J}
    (h : ∀ j, ‖f j‖ < c) : ‖∑ j ∈ s, f j‖ < c :=
  let ⟨_,_,le⟩ := exists_norm_finsetSum_le s f
  le.trans_lt (h _)

theorem spectral_detect (ht : Tame Y B.i) (hc : Cohesive Y)
    (ha : Ordinary L B.i a) {x} (hx : x ∈ Y.reg)
    (hs : Y.spectral B.i x = 1) (p : Y.Fiber (.id k) a)
    (h : ∀ j, ‖B.i (PowerSeries.coeff j (Y.taylor p.val x))‖ < 1) :
    False := by
  obtain ⟨P,y,c,r,hy,hlt⟩ := approx_inverse ht hc hx hs
  have re := Y.reg.sub_mem (Y.reg.algebraMap_mem P) (Y.reg.mul_mem r hx)
  have hp (j) : ‖B.i ((taylor a P).coeff j)‖ < 1 := by
    rw [← coeff_coe, ← Y.fiber_taylor_poly a p, ← sub_add_cancel (I P) (y*x),
      map_add,map_add,map_add]
    refine (norm_add_le_max ..).trans_lt
      (max_lt ((jet_bound ht ha re p j).trans_lt hlt) ?_)
    rw [map_mul,PowerSeries.coeff_mul,map_sum]
    refine ultra_sum_lt (fun m => ?_)
    rw [map_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((jet_bound ht ha r p _).trans hy)).trans_lt (h _)
  obtain ⟨t,_⟩ := Test.exists_eq (Y := Y) B.good.clean_none
  apply (c.unit (translate_gauss t.gauss ha.small)).not_lt
  have : ‖(taylor a P).eval₂ B.i t.w‖ < 1 := by
    rw [eval₂_eq_sum_range]
    refine ultra_sum_lt (fun j => ?_)
    rw [norm_mul,norm_pow,t.gauss.norm_eq_one,one_pow,mul_one]
    exact hp j
  simpa [taylor_apply,eval₂_comp,add_comm t.w] using this
theorem lab_inertia [Cover.LiftKit] (ht : Tame Y B.i) (hc : Cohesive Y)
    (σ : k →+* k) (c : Cover.Change σ Y Y)
    (hi : ∀ x, ‖B.i (σ x)‖ = ‖B.i x‖)
    (hin : ∀ x, ‖B.i x‖ ≤ 1 → ‖B.i (σ x - x)‖ < 1)
    (ha : Ordinary L B.i a) (p : Y.Fiber (.id k) a)
    (hp : ∀ x, p.val (c x) = σ (p.val x))
    {b : k} (hb : Ordinary L B.i b) (q q' : Y.Fiber (.id k) b)
    (hq : ∀ x, q'.val (c x) = σ (q.val x)) :
    q = q' := by
  classical
  by_contra ne
  obtain ⟨g,hg,u⟩ := ht
  have ht : Tame Y B.i := ⟨g,hg,u⟩
  rw [map_natCast] at u
  obtain ⟨x,hx,hj,hs⟩ := Cover.LiftKit.finite Y B.i hg u hb.small
    (B.good.disk hb.small (by rw [eval₂_at_apply]; exact hb.unit)) 1
    (fun i => if i.1 = q then 1 else 0) (by intro i; split <;> simp)
  have val (r : Y.Fiber (.id k) b) : r.val x = if r = q then 1 else 0 := by
    simpa [Cover.jets_apply] using congrFun hj (r,0)
  have reg := Y.reg.sub_mem (c.reg_iff.mpr hx.1) hx.1
  refine spectral_detect ht hc ha reg ?_ p ?_
  · apply le_antisymm
    · apply Cover.spectral_le zero_le_one
      intro r hr
      rw [map_sub]
      refine (norm_sub_le_max ..).trans (max_le ?_ ((Cover.le_spectral hx.1 r hr).trans hs))
      rw [← c.pt_apply]
      refine (Cover.le_spectral hx.1 _ (by rwa [c.z_pt])).trans ?_
      exact ((Cover.SpectralKit.finite _ _).congr (Cover.SpectralKit.finite _ _) hi hx.1).le.trans hs
    · have e := jet_bound ht hb reg q' 0
      simpa [hq, val,Ne.symm ne] using e
  · intro j
    have he := (jet_bound ht ha hx.1 p j).trans hs
    rw [map_sub, map_sub, Y.coeff_taylor, c.hasse_map, hp, ← Y.coeff_taylor]
    exact hin _ he

omit [IsAlgClosed Ω] in
theorem inertia [Cover.LiftKit] {ι : k →+* Ω}
    (hl : Good L ι) (ht : Tame Y ι) (hc : Cohesive Y)
    (σ : k →+* k) (c : Cover.Change σ Y Y)
    (hi : ∀ x, ‖ι (σ x)‖ = ‖ι x‖)
    (hin : ∀ x, ‖ι x‖ ≤ 1 → ‖ι (σ x - x)‖ < 1)
    (ha : Ordinary L ι a) (p : Y.Fiber (.id k) a)
    (hp : ∀ x, p.val (c x) = σ (p.val x))
    {b : k} (hb : Ordinary L ι b) (q q' : Y.Fiber (.id k) b)
    (hq : ∀ x, q'.val (c x) = σ (q.val x)) :
    q = q' := by
  obtain ⟨F,_,_,_,_,s,hs⟩ := Gauss.exists_laurent (Gauss.pullAbs ι) Gauss.nonarch_pullAbs
  have v (x) : ‖(s.comp HahnSeries.C) x‖ = ‖ι x‖ := hs.norm_C x
  let D : Lab L F := ⟨_,Gauss.nonarch_pullAbs,s,hs, {
    coeff n := by rw [v]; exact hl.coeff n
    leading := by rw [v]; exact hl.leading
    trailing y h := by rw [v]; exact hl.trailing y h }⟩
  have e (x) : ‖D.i x‖ = ‖ι x‖ := v x
  have o {z} (h : Ordinary L ι z) : Ordinary L D.i z :=
    ⟨(e z).le.trans h.small, (e _).trans h.unit⟩
  exact lab_inertia (by simpa only [Tame,e] using ht) hc σ c
    (by simpa only [e]) (by simpa only [e]) (o ha) p hp (o hb) q q' hq

end OAI.NumberTheory.Transcendence.Exponential.RR.K
