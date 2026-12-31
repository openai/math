module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler

/-!
# Tiny positive-width insertions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler

open Supply PIT Filter
open scoped Topology

variable {I : Type} {M : Machine I}

structure Wispy (s : Station I) (b : PIT.Batch M.N) : Prop where
  terms : ∀ R > 0, ∀ᶠ i in s.U.f, ∀ t : (b i).idx, ∃ Y : Tokens,
    ((b i).term t).g = deg Y ∧ Box s.F (s.K i) R Y
  wt : Tendsto (weight M b) s.U.f (𝓝 1)

class WispLaw : Prop where
  cash :
    ∀ {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
      {b : PIT.Batch M.N} {r : Region M},
    Aboard s p → (∀ i, (p i).Balanced) →
    Wispy s b → (∀ᶠ i in s.U.f, (M.bench i).S.Bank (r i)) →
    ∃ u, Full s b p u ∧ Tape.Uses u s.U r

lemma Feathery.wispy {s : Station I} {b : PIT.Batch M.N}
    (h : Feathery s b) : Wispy s b := by
  refine ⟨fun R hr => h.terms.mono fun i t x => ?_, h.wt⟩
  obtain ⟨Y,e,v,f,z⟩ := t x
  exact ⟨Y,e,v,f,by rw [z]; exact fun _ _ => rfl,by simp [z],
    by simpa [Tokens.widthR,z] using hr.le⟩

lemma WispLaw.filler (h : WispLaw) : Law where
  cash a b f := h.cash a b f.wispy

variable {s : Station I} {w : I → Tokens} {aux : ∀ i, M.N i}

lemma wispy_word (ha : Allowed s.U s.K s.F w)
    (hw : HasWidth s.U s.F w 0) (hr : ∀ i, (M.bench i).rank (aux i) = 1) :
    Wispy s (PIT.Batch.word w aux) where
  terms R hR := by
    have h : ∀ᶠ i in s.U.f, ∀ c : s.F, (w i).widthR c ≤ R := by
      refine eventually_all.mpr fun c => ?_
      have t : Tendsto (fun i => (w i).widthR c) s.U.f (𝓝 0) := by
        simpa [Tokens.widthR, Function.comp_def] using
          ((show Continuous (fun x : ℚ => (x : ℝ)) by fun_prop).tendsto _).comp
            (tendsto_pi_nhds.mp hw.tendsto c)
      exact t.eventually (ge_mem_nhds hR)
    filter_upwards [ha.valid,ha.fits,hw.current,hw.le,h] with i v f s' l b
    refine fun _ => ⟨w i,rfl,v,f,s',l,fun c => ?_⟩
    by_cases hc : c ∈ s.F
    · exact b ⟨c,hc⟩
    · simpa [Tokens.widthR,s' c hc] using hR.le
  wt := by
    suffices weight M (PIT.Batch.word w aux) = fun _ => 1 by
      rw [this]
      exact tendsto_const_nhds
    funext i
    change (∑ _ : Unit, (M.bench i).rank (aux i)) = _
    simp [hr]

lemma WispLaw.grain [WispLaw] {p : Lamps M} {r : Region M}
    (a : Aboard s p) (b : ∀ i, (p i).Balanced)
    (ha : Allowed s.U s.K s.F w) (hw : HasWidth s.U s.F w 0)
    (hr : ∀ i, (M.bench i).rank (aux i) = 1)
    (hbank : ∀ᶠ i in s.U.f, (M.bench i).S.Bank (r i)) :
    ∃ u, Full s (PIT.Batch.word w aux) p u ∧ Tape.Uses u s.U r :=
  WispLaw.cash a b (wispy_word ha hw hr) hbank

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler
