module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Near
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsModel

/-!
# The stable GL trace is an étale equivalence
-/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open KTheory

lemma traceGL_etIso (M : RingKModel) : EtIso M.traceGL where
  ker {R _ _ _ _} v i x hx := by
    have : Nontrivial R := v.domain_nontrivial
    have : x = 0 := (M.tau_injective R i) (hx.trans (map_zero _).symm)
    exact Near.pure (by rw [this,map_zero])
  lift {R _ _ _ _} v i x := by
    rcases eq_or_ne i 0 with rfl|hi
    · obtain ⟨a,ha,h⟩ := M.tau_lift x ⟨RingHom.ker v, RingHom.ker_isPrime _⟩
      exact Near.away a ha h
    exact Near.pure ((M.tau_bijective R hi).surjective _)

lemma EtProbe.traceGL {F : RingProbe} (c : EtProbe F) (M : RingKModel) : F.Weq M.traceGL :=
  c.weq (traceGL_etIso M)

end OAI.NumberTheory.Transcendence.MixedTate.DAK
