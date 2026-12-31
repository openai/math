module

public import OAI.NumberTheory.Langlands.Near.Pulse
public import OAI.NumberTheory.Langlands.Near.Disk
import OAI.NumberTheory.Langlands.Near.Shrink
import OAI.ArithmeticGeometry.Langlands.NA.Ultra
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Comparison away from residue characteristic
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open NearDisc

variable {p ℓ : ℕ} [Fact p.Prime] {H : Type} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H]

namespace Samples

open ArithmeticGeometry.Langlands

variable (S : Samples (analytic p) H) (χ : H →* Cp p)

private def voice (f : Column (D p) H (Cp p)) : Prop :=
  f ∈ S.A ∧ ∀ k, deck k f = χ k • f

variable [Fintype H]

private lemma initVoice : ∃ f, voice S χ f ∧ f (0,1) = 1 := by
  obtain ⟨f, hf, h1, cut⟩ := S.indicator 0 1
  refine ⟨∑ i, χ i • deck i⁻¹ f, ⟨S.A.sum_mem (fun i _ => S.A.smul_mem (S.move _ hf) _),
    fun k => ?_⟩, ?_⟩
  · rw [map_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight k⁻¹) _ _ (fun i => ?_)
    rw [map_smul, smul_smul, ← deck_mul]
    have e : χ k * χ (i * k⁻¹) = χ i := by
      rw [mul_comm, ← map_mul, inv_mul_cancel_right]
    simp only [Equiv.coe_mulRight, e, mul_inv_rev, inv_inv]
  · rw [Row.sum_apply, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
    · simp [h1]
    · intro i _ hi
      simp [cut _ (inv_ne_one.mpr hi)]

variable [DiskLaw]

private lemma clearVoice (hp : 0 < ℓ) (po : ∀ k, χ k ^ ℓ = 1) :
    ∃ f, voice S χ f ∧ ∃ a, Perfect a ∧ base a = f ^ ℓ := by
  let a (f : Column (D p) H (Cp p)) := Row.pull (fun x => (x, (1:H))) (f ^ ℓ)
  have eq (f) (h : voice S χ f) : base (a f) = f ^ ℓ := by
    ext ⟨x,k⟩
    have hk := DFunLike.congr_fun (h.2 k) (x,1)
    simp at hk
    simp [a, hk, mul_pow, po]
  have mem (f) (h : voice S χ f) : a f ∈ analytic p :=
    S.scalar (by rw [eq f h]; exact pow_mem h.1 ℓ)
  obtain ⟨f, hf, hv⟩ := initVoice S χ
  have hn : 0 < ‖a f‖ := lt_of_lt_of_le (by simp [a, hv]) ((a f).le 0)
  suffices ∀ g, voice S χ g → ∀ x, a g x = 0 → ∃ i, voice S χ i ∧ pin x ^ ℓ * a i = a g by
    obtain ⟨g,h,_,perf⟩ := remove_zeros _ _ mem _ hp this f hf hn
    exact ⟨g,h,_,perf,eq _ h⟩
  intro g hg x hx
  have z (k) : g (x,k) = 0 := by
    have e := DFunLike.congr_fun (eq g hg) (x,k)
    rw [base_apply, hx, Row.pow_apply] at e
    exact of_not_not fun h => pow_ne_zero _ h e.symm
  obtain ⟨i, hi, rfl, _⟩ := S.pin_divide x g hg.1 z
  refine ⟨i, ⟨hi, fun k => ?_⟩, ?_⟩
  · apply S.pin_cancel x (S.move k hi) (S.A.smul_mem hi _)
    simpa [mul_smul_comm] using hg.2 k
  · ext y
    simp [a, mul_pow]

private lemma highVoice (hp : 0 < ℓ) (po : ∀ k, χ k ^ ℓ = 1) :
    ∃ f, voice S χ f ∧ f (0,1) = 1 ∧ ‖f ^ ℓ - 1‖ < 1 := by
  obtain ⟨f,h,a,v,e⟩ := clearVoice S χ hp po
  let z := f (0,1)
  have ez : a 0 = z ^ ℓ := by
    simpa using DFunLike.congr_fun e (0,1)
  obtain ⟨c,n,close⟩ := v.close
  have cz : ‖z^ℓ - c‖ < ‖a‖ := by
    simpa [ez] using lt_of_le_of_lt (Row.le _ 0) close
  have nz := (NA.norm_eq (cz.trans_eq n.symm)).trans n
  have vp := lt_of_le_of_lt (norm_nonneg _) close
  have hn : z ≠ 0 := by
    intro hz; rw [hz,zero_pow hp.ne',norm_zero] at nz; exact vp.ne nz
  refine ⟨z⁻¹ • f, ⟨S.A.smul_mem h.1 _, fun k => by rw [map_smul,h.2,smul_comm]⟩,
    show z⁻¹ * z = 1 from inv_mul_cancel₀ hn, ?_⟩
  have gap : ‖a - algebraMap (Cp p) _ (z ^ ℓ)‖ < ‖a‖ := by
    apply NA.sub_trans_lt close
    rwa [norm_sub_rev, ← map_sub, norm_algebraMap']
  rw [smul_pow, inv_pow, ← e]
  have one : (1 : Column (D p) H (Cp p)) =
      (z^ℓ)⁻¹ • base (algebraMap (Cp p) _ (z^ℓ)) := by
    rw [base.commutes, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hn), map_one]
  rwa [one, ← smul_sub, ← map_sub, norm_smul, norm_inv, nz, norm_base,
    inv_mul_lt_iff₀ vp, mul_one]

private lemma voidVoice [Fact ℓ.Prime] (ne : ℓ ≠ p) (po : ∀ k, χ k ^ ℓ = 1)
    (single : Single S.A) (k : H) :
    χ k = 1 := by
  have pr := Fact.out (p:=ℓ.Prime)
  let m := ℓ.totient
  let d := p^m / ℓ
  have q : p ^ m = ℓ*d + 1 := by
    have co := (Nat.coprime_primes (Fact.out (p:=p.Prime)) pr).mpr (Ne.symm ne)
    have e := Nat.mod_add_div (p^m) ℓ
    have hm : p^m % ℓ = 1 % ℓ := Nat.ModEq.pow_totient co
    rw [hm, Nat.mod_eq_of_lt pr.one_lt] at e
    rw [add_comm]; exact e.symm
  obtain ⟨f,h,one,gap⟩ := highVoice S χ pr.pos po
  have pow : ‖f ^ ℓ‖ = 1 := by
    simpa using NA.norm_eq (gap.trans_eq norm_one.symm)
  have bound : ‖f‖ ≤ 1 := by
    refine Row.bound' fun x => ?_
    by_contra! gt
    have a := (f ^ ℓ).le x
    rw [pow, Row.pow_apply, norm_pow] at a
    exact (one_lt_pow₀ gt pr.ne_zero).not_ge a
  have shrink {x y : Column (D p) H (Cp p)} (hx : ‖x - 1‖ < 1) (hy : ‖y‖ ≤ 1) :
      ‖x*y - y‖ < 1 := by
    rw [← sub_one_mul]
    exact ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) hy)).trans_lt hx
  have gapPow (n : ℕ) : ‖(f ^ ℓ) ^ n - 1‖ < 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact NA.sub_trans_lt (shrink ih pow.le) gap
  have flash : ‖f ^ (p^m) - f‖ < 1 := by
    rw [q, pow_succ, pow_mul]
    exact shrink (gapPow _) bound
  obtain ⟨e,he,flag,hit⟩ := S.detect (Nat.totient_pos.mpr pr.pos) h.1 flash
  have seen : e (0,k) = 1 := by
    rw [single he flag _ (0,1)]
    exact (hit _ (by rw [one, one_pow])).mpr one
  have val : f (0,k) = χ k := by
    simpa [one] using DFunLike.congr_fun (h.2 k) (0,1)
  rw [← val]
  exact (hit _ (by rw [val, q, pow_succ, pow_mul, po, one_pow, one_mul])).mp seen

private lemma trivial [Fact ℓ.Prime] (ne : ℓ ≠ p) (hq : IsPGroup ℓ H)
    (single : Single S.A) : Subsingleton H := by
  cases subsingleton_or_nontrivial H
  · assumption
  obtain ⟨r, hr⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Cp p) ℓ
  obtain ⟨χ,po,k,rfl⟩ := has_character hq r hr.pow_eq_one
  exact (hr.ne_one (Fact.out (p:=ℓ.Prime)).one_lt (voidVoice S χ ne po single k)).elim

end Samples

variable [DiskLaw]

private lemma tiny [CompactSpace H] (S : Samples (analytic p) H) [Fact ℓ.Prime]
    (ne : ℓ ≠ p) (h : Beats ℓ H) (single : Single S.A) (k : H) : k = 1 := by
  by_contra neq
  obtain ⟨f,hf,cut⟩ := S.sep 0 neq
  obtain ⟨U,u⟩ := S.smooth hf
  have one : Single (S.atLevel U).A := by
    intro g hg flag x y
    obtain ⟨x,x'⟩ := x; obtain ⟨y,y'⟩ := y
    obtain ⟨x',rfl⟩ := code_surj U x'
    obtain ⟨y',rfl⟩ := code_surj U y'
    exact single (f := infl (code U) g) hg (fun _ => flag _) (x,x') (y,y')
  have := (S.atLevel U).trivial ne (h U) one
  exact cut (by simpa using DFunLike.congr_fun (u.shift
    (show code U k = code U 1 from Subsingleton.elim _ _)) (0,1))

public theorem away [PulseLaw] : Away := by
  intro p ℓ n _ _ ne G H _ _ _ _ T
  apply T.shrink (PulseLaw.converges ℓ n)
  intro K _ _ _ _ R pulse single init
  filter_upwards with y x L hit
  refine ⟨L,L.isUnit, fun g hg => ?_⟩
  have e := R.ride_eq g y 1
  rw [tiny R.S ne (beats R pulse) single (R.ride g y 1), map_one, mul_one, init] at e
  have j := (hit g hg).2
  rw [mul_inv_eq_one.mp e.symm] at j
  exact congrArg Units.val j

end OAI.NumberTheory.Langlands.Near
