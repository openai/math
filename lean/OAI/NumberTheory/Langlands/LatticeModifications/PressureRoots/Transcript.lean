module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Bulletin
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Longer

/-!
# Relaying all trials

Seam for the duration side of the story.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open Filter

variable [GenericKit.{0}]
  {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}

abbrev Lab.Trial.program {w : Word l} {Λ : Lab S p} (a : Trial Λ w)
    (f : Fleet R p) (v : Viewport a.U) :=
  a.b.program a.r.station w.a a.U f v

def Transcript (f : Fleet R p) (Λ : Lab S p) (w : Word l) :=
  ∀ a : Lab.Trial Λ w, ∃ v s, Relay (a.program f v) a.test s

variable {Λ : Lab S p} {w : Word l} {f : Fleet R p} {I : Type}

lemma Transcript.uniform (t : Transcript f Λ w)
    (q : Filter I) [q.NeBot] (r : Run I w) (h : r.Valid q) (b : Bank) {d}
    (grow : ∀ U : UFrame I, r.Valid U.f →
      ∃ v : Viewport U, (∀ i, v.width i = 1) ∧
        (b.program r.station w.a U f v).Grows d) :
    Λ.Uniform r.station w.a q b d := by
  apply Lab.sampled_of_ultrafilter (b.tier_mono ..)
  intro U le
  have hr := h.mono le
  obtain ⟨v,width,g⟩ := grow U hr
  exact ⟨hr.ci,Relay.sampled Λ _ width g (fun s hs => t ⟨I,r,U,hr,s,hs,b⟩)⟩

lemma Transcript.single (t : Transcript f Λ w) : Nonempty f.Single := by
  obtain ⟨a⟩ := Λ.trial_nonempty w
  obtain ⟨_,s,g⟩ := t a
  have := g.probability
  exact (MeasureTheory.nonempty_of_isProbabilityMeasure a.test.prob).map s

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
