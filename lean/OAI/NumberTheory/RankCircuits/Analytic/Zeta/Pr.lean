module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Ideals
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.FreeEuler
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Split

/-! Dedekind primes give atoms with free generation. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open NumberField

variable (K : Type*) [Field K] [NumberField K]

abbrev Pr := Σ p : Nat.Primes, Over K p

variable {K}

namespace Pr
variable (i : Pr K)

abbrev prime : Ideal (𝓞 K) := i.2.val

omit [NumberField K] in lemma isp : i.prime.IsPrime := inferInstance

lemma nz : i.prime ≠ ⊥ :=
  Ideal.ne_bot_of_liesOver_of_ne_bot (bp_nonzero i.1) _

lemma max : i.prime.IsMaximal := i.isp.isMaximal i.nz

def atom : II K :=
  ⟨i.prime, mem_nonZeroDivisors_of_ne_zero i.nz⟩

omit [NumberField K] in
lemma ext {i j : Pr K} (h : i.prime = j.prime) : i = j := by
  have hb : bp i.1 = bp j.1 := by
    rw [Ideal.over_def i.prime (bp i.1), h, ← Ideal.over_def _ (bp j.1)]
  apply_fun Ideal.absNorm at hb
  have hp : i.1 = j.1 := Subtype.ext (by simpa [bp, Ideal.absNorm_span_natCast] using hb)
  obtain ⟨p,i⟩ := i
  obtain ⟨q,j⟩ := j
  obtain rfl : p = q := hp
  congr 1
  exact Subtype.ext h

omit [NumberField K] in
lemma of_max (P : Ideal (𝓞 K)) (hP : P.IsMaximal) :
    ∃ i : Pr K, i.prime = P := by
  let I := P.under ℤ
  have h : I.IsMaximal := inferInstance
  have hp : Prime I := (Ideal.prime_iff_isPrime h.ne_bot_of_isIntegral_int).mpr h.isPrime
  let p : Nat.Primes := ⟨_, (Int.prime_absNorm I).mpr hp⟩
  exact ⟨⟨p, ⟨P, hP.isPrime, ⟨Int.ideal_span_absNorm_eq_self I⟩⟩⟩, rfl⟩

end Pr

abbrev iiCancel : CancelCommMonoid (II K) where
  mul_left_cancel _ _ _ := mul_left_cancel

attribute [local instance] iiCancel

variable (K)

def factorization : FreeEuler.Atoms (Pr K) (II K) where
  g := Pr.atom
  clean i a := ¬ a.val ≤ i.prime
  base i h := i.isp.ne_top (top_le_iff.mp ((Ideal.one_eq_top.ge).trans h))
  avoid i j hn a ha h := by
    have hle := (i.isp.mul_le.mp h).resolve_right ha
    exact hn (Pr.ext (j.max.eq_of_le i.isp.ne_top hle).symm)
  dirty i a h := h Ideal.mul_le_left
  gen p hp step := by
    have wf : WellFounded (fun a b : II K => a.val > b.val) :=
      InvImage.wf _ wellFounded_gt
    intro a
    induction a using wf.induction with
    | h a ih =>
      by_cases ha : a.val = ⊤
      · exact (show a = 1 from Subtype.ext (ha.trans Ideal.one_eq_top.symm)) ▸ hp
      obtain ⟨P,hP,h⟩ := Ideal.exists_le_maximal _ ha
      obtain ⟨i,rfl⟩ := Pr.of_max P hP
      obtain ⟨b,hb⟩ := Ideal.dvd_iff_le.mpr h
      have ha0 := mem_nonZeroDivisors_iff_ne_zero.mp a.property
      rw [hb] at ha0
      let j : II K := ⟨b,mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul ha0)⟩
      obtain rfl : a = i.atom * j := Subtype.ext hb
      apply step _ _ (ih _ ?_)
      refine lt_of_le_of_ne Ideal.mul_le_right ?_
      intro he
      have h1 : i.atom * j = 1 * j := by rw [one_mul]; exact Subtype.ext he
      exact hP.ne_top ((congrArg Subtype.val (mul_right_cancel h1)).trans Ideal.one_eq_top)

end OAI.NumberTheory.RankCircuits.Zeta
