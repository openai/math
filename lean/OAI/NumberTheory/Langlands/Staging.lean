module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale

/-!
# Staging operations
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush

open Supply Travel Emission _root_.CategoryTheory Filter Topology
open scoped Ac


variable {I J I' J' : Type} {U : UFrame I} {U' : UFrame I'}
  {V : UFrame J} {V' : UFrame J'}

abbrev stageStep (V : UFrame J) : V.Branch (stage V) :=
  .left V (fun _ => frame)

abbrev staged (b : U.Branch V) : U.Branch (stage V) :=
  b.trans (stageStep V)

abbrev stageMap (f : J' → J) (j : StageIdx J') : StageIdx J :=
  ⟨f j.1, j.2⟩

abbrev stageReindex (r : V'.Reindex V) : (stage V').Reindex (stage V) :=
  r.spreads (fun _ => .id frame)

abbrev stageSample {H : I → Type} {Z : ∀ i, UFrame (H i)}
    (r : (U.bind Z).Reindex V) :
    (U.bind (fun i => stage (Z i))).Reindex (stage V) :=
  r.spreadsSample (fun _ => frame)

lemma tempo_valid (h : mainTempo.Valid) : tempo.Valid := h.play _

lemma finalTempo_valid (h : tempo.Valid) : (finalTempo V).Valid := h.play _

lemma stage_sync (f : J' → J) (h : (finalTempo V).Valid) (h' : (finalTempo V').Valid) :
    (finalTempo V).Sync (stageMap f) (finalTempo V') :=
  ⟨h,h',fun _ => rfl,fun _ => rfl,fun _ _ e => e⟩

lemma stage_bridges (f : J' → J) :
    (stageStep V).Bridges (stageStep V') f (stageMap f) :=
  ⟨fun _ => rfl,fun _ _ e => e⟩

lemma _root_.OAI.NumberTheory.Langlands.UFrame.Branch.Bridges.staged {b : U.Branch V} {b' : U'.Branch V'}
    {f : I' → I} {e : J' → J} (h : b.Bridges b' f e) :
    (staged b).Bridges (staged b') f (stageMap e) :=
  h.seq (stage_bridges e)

lemma staged_le {b : U.Branch V} {t : Tempo U} (h : tempo.Valid) (hv : t.Valid) :
    t.roll (staged b) ≤ finalTempo V :=
  Tempo.left_le_right (hv.play b.playback) h

lemma stageSample_bijective {H : I → Type} {Z : ∀ i, UFrame (H i)}
    {r : (U.bind Z).Reindex V} (bij : Function.Bijective r) :
    Function.Bijective (stageSample r) := by
  constructor
  · rintro ⟨i,h,s⟩ ⟨j,g,t⟩ e
    have eg : (⟨i,h⟩ : Sigma H) = ⟨j,g⟩ := bij.1 (congrArg Sigma.fst e)
    cases eg
    have : s = t := congrArg (fun x : StageIdx J => x.2) e
    rw [this]
  rintro ⟨j,s⟩
  obtain ⟨⟨i,h⟩,rfl⟩ := bij.2 j
  exact ⟨⟨i,h,s⟩,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rush
