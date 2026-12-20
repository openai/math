/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Book.Tighten

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally HX HX.Obj Square Square.Curve Setup
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}
variable [Soundness]

namespace Setup.Bank

def empty (k : Setup z) : Bank k ⟨Empty⟩ where
  s := fun i => Empty.elim i
  good := fun i => Empty.elim i

def single {s : Slot} (h : s.Good k.f) : Bank k ⟨Unit⟩ where
  s := fun _ => s
  good := fun _ => h

theorem singleton (b : Bank k I) (i : I) (all : ∀ j, j = i)
    {Z C} (h : k.Clean C Z) :
    k.Depicts (b.s i) Z (k.loose (b.s i) Z) ∧
    - ((k.body (b.s i) 0).d (k.loose (b.s i) Z)).val +
      (k.rebate (b.s i) (k.source k.W.v Z) ⊥).val
    ≤ₐ[k.f.v] (C + (b.s i).nu) * ((k.debt Z).val + (b.s i).mu) + C * (k.debt Z).val := by
  have a : b.Apart {i} := by simp [Apart]
  constructor
  · rw [← b.see_top]
    exact depict h a (fun _ _ => rfl) b.tuned_top (by simp) rfl
  have e : b.Change i (b.mute {i}) ⊤ :=
    ⟨le_top, fun {j} ne => (ne (all j)).elim⟩
  have val := e.value h.toRegular (b.tuned_mute {i}) b.tuned_top 0
  rw [zero_mul,response,returnFee,run_top,show (b.mute {i} i).1 = ⊥ by simp [mute],
    Bundle.d_bot,Hom.pass,sup_bot_eq,← Setup.loose] at val
  have up := pot_upper h.toRegular a
  have univ : (Finset.univ : Finset I) = {i} :=
    Finset.ext fun j => by rw [all j]; simp
  unfold total slope at up
  rw [univ,Finset.sum_singleton,Finset.sum_singleton] at up
  xrtrop only [val,up,b.pot_lower h.toRegular,h.small,h.mod_debt,b.ν_bounds i,b.μ_bounds i]

end Setup.Bank

theorem tight : Tight where
  loss_nonneg h _ lo hi := Short.loss_nonneg ⟨lo,hi⟩ h
  loss_le h _ lo hi := loss_debt lo hi h
  source_upper h _ lo hi := (Bank.empty _).source_ceiling h ⟨lo,hi⟩
  source_lower h _ lo hi := h.below ⟨lo,hi⟩
  spec_enter k _ hs _ hp := k.enter_spec hs hp
  loose hs _ _ h := ((Bank.single hs).singleton () (fun _ => rfl) h).1
  loose_rebate hs _ _ h := ((Bank.single hs).singleton () (fun _ => rfl) h).2

end OAI.NumberTheory.RankCircuits.SQ
