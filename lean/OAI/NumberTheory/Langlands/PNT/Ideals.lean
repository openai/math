module

public import OAI.NumberTheory.Langlands.PNT.Basic
public import OAI.NumberTheory.Langlands.PlacesDefs
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! Indexings by finite places. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT
open _root_.NumberField

variable (K : Type) [Field K] [NumberField K]

/-- Index all prime ideals by norm. -/
def ideals : Size (FinPlace K) where
  q := FinPlace.q
  two_le v := v.one_lt_q
  finite := FinPlace.finite_q_le

/-- Index all prime ideals by the norm of the rational prime below them. -/
def overPrimes : Size (FinPlace K) where
  q v := v.p
  two_le v := v.p.property.two_le
  finite n := by
    have hn : Ideal.span {(n.factorial : 𝓞 K)} ≠ 0 :=
      mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast n.factorial_ne_zero)
    exact (Ideal.finite_factors hn).subset fun (v : FinPlace K) hv =>
      Ideal.dvd_span_singleton.mpr ((v.natCast_mem _).mpr
        (Nat.dvd_factorial v.p.property.pos hv))

variable {K} (v : FinPlace K)

@[simp] lemma ideals_q : (ideals K).q v = v.q := rfl
@[simp] lemma ideals_L : (ideals K).L v = Real.log v.q := rfl

@[simp] lemma overPrimes_q : (overPrimes K).q v = v.p := rfl
@[simp] lemma overPrimes_L : (overPrimes K).L v = Real.log (v.p : ℕ) := rfl

end OAI.NumberTheory.Langlands.PNT
