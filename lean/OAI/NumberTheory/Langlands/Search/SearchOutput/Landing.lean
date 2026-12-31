module

public import OAI.NumberTheory.Langlands.RankLimit.Reaches
public import OAI.NumberTheory.Langlands.Search.Output
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# From search output to upper capped convergence
-/

open Filter

namespace OAI.NumberTheory.Langlands.Search

variable {I : Type} {d : Setup I}
    {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)] [∀ w, CutOK (S w)]
    {H : ∀ w : d.Ω, Score (L w.2) → Score (S w)}
    {h : ∀ w, S w → EReal}
    {x : ∀ w : d.Ω, Tray d.g (d.n w.2) (L w.2)}
    {S₀ : Type} [CompleteLattice S₀] [Ranked S₀] [CutOK S₀]
    {t : d.Ω → ℝ} {dest : RankLimit d.W (Harbor d H x) t S₀}

public theorem SearchOutput.reaches
    (hO : SearchOutput d H h x) (hm : 0 < den S₀)
    {f : ∀ i, Score (L i)} (hf : d.U.SBounded f)
    (hb : (received d H x dest f).Bounded) :
    dest.Reaches (fun w => restricted d H x w (f w.2)) (received d H x dest f) := by
  have hA := hO.arrival dest hm
  refine RankLimit.reaches_of_high hb ?_ (hA.receives hf) ?_
  · obtain ⟨a, b, hf⟩ := hf
    filter_upwards [hO.l2, d.snd.tendsto.eventually hf] with w hw hw'
    have : (f w.2).Bounded := ⟨a, b, hw'⟩
    exact hw _ this.l2
  · intro a
    obtain ⟨b, c, hf⟩ := hf
    refine ⟨max a c, le_max_left .., ?_⟩
    have hf' : ∀ᶠ i in d.U.f, (f i).InRange b (max a c) :=
      hf.mono fun _ hi => ⟨hi.1, hi.2.trans (Score.constant_mono (le_max_right ..))⟩
    have h := hA.cap hf'
    exact ⟨hb.l2, h.1, h.2.1, h.2.2⟩

end OAI.NumberTheory.Langlands.Search
