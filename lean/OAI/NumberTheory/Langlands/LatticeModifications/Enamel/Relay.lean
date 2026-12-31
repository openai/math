module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel.Skein
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Physical
import OAI.NumberTheory.Langlands.Settlement

/-!
# Exponent order respects stripes

Smaller exponent = faster.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enamel

open Supply

-- Terminology: global stripe = row; local stripe within batch
-- (Token.stripe) = bin.
lemma stripe_local (t : Token) : t.stripe = bin t := rfl

private lemma front {t u : Token} (e : t.addr.batch = u.addr.batch) (h : bin t < bin u) :
    Tray.part t = 0 := by
  cases k : t.kind with
  | mark _ _ =>
    have g : bin t = 2 ^ t.addr.batch - 1 := by rw [bin, k]
    have := bin_lt u
    rw [e] at g
    omega
  | _ => simp [Tray.part, Kit.score, k]

lemma advance {t u : Token} {k k' j j' c c' q q'}
    (h : t.addr.n < u.addr.n ∨ t.addr.n = u.addr.n ∧ row t < row u) :
    (Request.core u k' j' c' q').badge.exp < (Request.core t k j c q).badge.exp := by
  rw [Request.exp_lt]
  simp only [Request.priority, Prod.Lex.toLex_lt_toLex]
  rcases h with g | ⟨e, g⟩
  · exact .inl (Nat.succ_lt_succ g)
  refine .inr ⟨congrArg Nat.succ e, ?_⟩
  rcases lt_trichotomy t.addr.batch u.addr.batch with a | a | a
  · exact .inl a
  · have b : bin t < bin u :=
      lt_of_not_ge fun n => g.not_ge (stripe_mono (bin_lt u) (.inr ⟨a.symm, n⟩))
    refine .inr ⟨a, ?_⟩
    have k : Tray.part t ≤ Tray.part u := (front a b).le.trans (Nat.zero_le _)
    rcases lt_or_eq_of_le k with p | p
    · exact .inl p
    · exact .inr ⟨p, .inl b⟩
  · exact (g.not_ge (stripe_mono (bin_lt u) (.inl a))).elim

end OAI.NumberTheory.Langlands.LatticeModifications.Enamel
