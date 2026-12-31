module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin.Cash
public import OAI.NumberTheory.Langlands.Rigid

/-! Scalar visible pitch. Infinity statements apply to *lit* evaluations;
no assumption that all are lit here. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin

open ArithmeticIntersections Arith Patch _root_.MeasureTheory
open scoped ENNReal

variable {B : Base} [B.Valid] [B.R.Grouping] [B.R.GroupingEval]
    (p : B.Prelim)
local notation "m" => B.artin F


open TimeGroup

@[expose] def wave (v : Option Nat.Primes) : Set Z := insert 1 (signal v).support

theorem wave_none : wave none = Set.univ := by
  rw [wave, Measure.support_eq_univ]
  simp

theorem wave_injective : Function.Injective wave := by
  have aux (v : Option Nat.Primes) (q : Nat.Primes) (h : wave v = wave (some q)) :
      some q = v := by
    obtain ⟨U,-,ho,⟨z,hz⟩,hmiss,hpos⟩ := open_cell v
    obtain ⟨u,hu,hs⟩ : ∃ u ∈ U, u ∈ wave v := by
      by_cases hv : v = none
      · exact ⟨z,hz,by rw [hv,wave_none]; trivial⟩
      obtain ⟨u,hu,pos⟩ := hpos hv
      refine ⟨u,hu,.inr ?_⟩
      rw [Measure.mem_support_iff_forall]
      exact fun U hU => pos.trans_le (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
    rw [h] at hs
    rcases hs with rfl|hs
    · exact (ho hu).elim
    by_contra ne
    exact Set.disjoint_left.mp (hmiss q ne) hu hs
  rintro (_|q) (_|r) h
  · rfl
  · exact (aux _ _ h).symm
  · exact aux _ _ h.symm
  · exact aux _ _ h.symm

theorem wave_p (q : Nat.Primes) (z) :
    z ∈ wave (some q) ↔ ∃ j : ℤ, z.1.toAdd = j * logPrime q := pitch_iff q z

theorem wave_ne (v) : ∃ z ∈ wave v, z ≠ 1 := by
  cases v with
  | none =>
    rw [wave_none]
    obtain ⟨z,hz⟩ := exists_ne (1 : Z)
    exact ⟨_,trivial,hz⟩
  | some q =>
    refine ⟨(Multiplicative.ofAdd (logPrime q),1), (wave_p _ _).mpr ⟨1,by simp⟩, fun he => ?_⟩
    exact (pitch_half q).not_gt (lt_of_eq_of_lt
      (congrArg (fun z : Z => z.1.toAdd) he) (by norm_num))

variable [B.R.NeutralTensor]
    (s : (B.artin F).Staged)

include p s

theorem depth_prime (q : Nat.Primes) (y : (B.prime q).Eval) :
    (m).depthSupport y = wave (some q) :=
  PrimeMotion.depthSupport_eq (fun _ hf => prime_density p q y (s.contact.cone hf))

theorem lit_prime (q : Nat.Primes) (y : (B.prime q).Eval) : (m).Lit y := by
  rw [PrimeMotion.Lit, depth_prime p s]
  exact wave_ne _

variable [SlopeKit B.R] [EvalPointKit B.R] [HavePointCore]

theorem depth_lit (v) (y : (B.compact v).Eval) (hl : (m).Lit y) :
    (m).depthSupport y = wave v := by
  cases v with
  | none =>
    rw [wave_none]
    refine Set.eq_univ_of_forall fun z => ?_
    exact (show z = (z.1,1) from ext rfl) ▸ p.time archMean_eq s hl z.1
  | some q => exact depth_prime p s q y

@[expose] def OnPitch (v : Option Nat.Primes) (x : (m).Pt) : Prop :=
  ∀ z : Z, z • x = x ↔ z ∈ wave v

omit p s [B.Valid] [B.R.Grouping] [B.R.GroupingEval] [SlopeKit B.R]
  [EvalPointKit B.R] [HavePointCore] in
theorem OnPitch.smul {v} {x : (m).Pt} (h : OnPitch v x) (w : Z) : OnPitch v (w • x) := by
  intro z
  rw [← mul_smul, show z*w=w*z from ext (mul_comm ..), mul_smul, smul_left_cancel_iff]
  exact h z

theorem pitch_lit (v) (y : (B.compact v).Eval) (hl : (m).Lit y)
    (x : (m).Pt) (he : (m).D.restrictSpec y.point = x.toPoint) : OnPitch v x := by
  intro z
  rw [← depth_lit p s v y hl]
  obtain ⟨_,_,_,h⟩ := s
  exact (h.depthSupport_iff he).symm

theorem miss {w v} (hne : w ≠ v) {U : Set (m).Pt} (hu : ∀ x ∈ U, OnPitch v x) :
    OrbitScene.event (B.compact w) U = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro y ⟨x,hx,he⟩
  have eq : (m).depthSupport y = wave v := by
    obtain ⟨_,_,_,h⟩ := s
    exact Set.ext fun z => (h.depthSupport_iff he.symm).trans (hu x hx z)
  have hl : (m).Lit y := by rw [PrimeMotion.Lit, eq]; exact wave_ne v
  exact hne (wave_injective ((depth_lit p s w y hl).symm.trans eq))

end OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin
