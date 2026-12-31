module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Summer
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.IntegerDb
public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw

/-! # Consequences on the direct window -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open DG PIT Supply
open _root_.CategoryTheory Filter

noncomputable section

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I}
  {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}


namespace Sweet

attribute [local instance] SummerLaw.cast SummerLaw.canvas

variable [SummerLaw] [Serre.Available.{0}] (h : x.Sweet U F m)

local notation "B" => x.tome U F m
local notation "V" => x.venue U Seal.Mode.direct F m

include h

lemma high (v : (B).seeds.Obj) :
    ∀ᶠ p in (B).studio.test.high, (B).roll.live v p := by
  obtain ⟨_, k⟩ := h.production
  exact k.valid.tail v

lemma resolves : (B).studio.test.Resolves := by
  obtain ⟨_, k⟩ := h.production
  exact k.rich.resolves

lemma tube : F.cone.tube.Nonempty := by
  obtain ⟨_, k⟩ := h.production
  obtain ⟨z, t, _⟩ := k.valid.tiny .direct Empty Empty.elim one_pos
  exact ⟨z, t⟩

lemma dc {z} (hz : z ∈ F.cone.tube) : ((V).P.price z).DirectComplete := by
  obtain ⟨_, k⟩ := h.production
  exact (k.valid.ready.complete .direct hz).direct trivial

lemma noNeg (v w : (B).seeds.Obj) :
    (V).C.NoNeg ((B).X F.cone .direct v) ((B).X F.cone .direct w) := by
  obtain ⟨_, k⟩ := h.production
  obtain ⟨z, _, l⟩ := k.valid.tiny .direct Bool (fun b => if b then w else v)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ((V).P.price z).noNeg_heart (p := -(1/2)) ⟨_, ?_⟩ ⟨_, ?_⟩
  · rw [show -(1/2 : ℝ)+1 = 1/2 by norm_num]; exact l false
  · rw [show -(1/2 : ℝ)+1 = 1/2 by norm_num]; exact l true

omit [SummerLaw] in
lemma gift [Shuttle.TicketLaw] : ∃ s, x.Gift U F m s := by
  obtain ⟨_, _, _, d⟩ := h
  exact ⟨_, d.gift⟩

end Sweet

end

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
