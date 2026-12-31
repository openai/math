module

public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Sb.Prod

/-!
# Length in Koszul sequences
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {O X Y Z : C}

theorem bip.lift_pull_prod (a : Mor O X) (b : Mor O Y) (U : Sb X) (V : Sb Y) :
    (bip.lift a b).pull (U.prod V) = a.pull U ⊓ b.pull V := by
  change (bip.lift a b).pull (bip.fst.pull U ⊓ bip.snd.pull V) = _
  simp [Mor.pull_inf, ← Mor.seq_pull]

theorem bip.desc_push_prod (c : Mor X Z) (d : Mor Y Z) (U : Sb X) (V : Sb Y) :
    (bip.desc c d).push (U.prod V) = c.push U ⊔ d.push V := by
  apply eq_of_forall_ge_iff
  intro W
  simp [Mor.push_le_iff, Sb.prod_le, ← Mor.seq_pull]

variable {M : Type*} [AddCommMonoid M] [PartialOrder M] (ℓ : Length C M)

theorem Length.sb_of_short {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g)
    (U : Sb Y) : ℓ.sb U = ℓ.sb (f.pull U) + ℓ.sb (g.push U) := by
  rw [← ℓ.sb_push_monic h.monic, Mor.push_pull, h.exact.range, add_comm, ℓ.sb_push_add]

theorem Length.sb_koszul {a : Mor O X} {b : Mor O Y} {c : Mor X Z} {d : Mor Y Z}
    (h : ShortExactA (bip.lift a b) (bip.desc c (-d))) (U : Sb X) (V : Sb Y) :
    ℓ.sb U + ℓ.sb V = ℓ.sb (a.pull U ⊓ b.pull V) + ℓ.sb (c.push U ⊔ d.push V) := by
  rw [← ℓ.sb_prod, ℓ.sb_of_short h, bip.lift_pull_prod, bip.desc_push_prod, Mor.neg_push]

end OAI.NumberTheory.Langlands
