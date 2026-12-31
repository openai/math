module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Session.Twin

/-!
# Reserve a placement for pricing
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F : N} {A B : Shape} {ι κ τ : Type}

namespace Session.Twin

variable {g : Gallery D} {s : Session g A.pos}
    (T : s.Twin) (p : A.pos → Bool) {b : Book g A.pos m}

lemma reserve (h : b.support ⊆ T.clear p) :
    ∃ c : Book g A.pos (m.plus A),
      b.Into c (.plus ..) ∧ s.Sees c ∧
      ∀ i, c.site (.inr i) = s.b.site (T.pick p i) := by
  let f : (m.plus A).A.pos ↪ g.Site A.pos :=
    ⟨Sum.elim b.site ((T.pick p).trans s.b.site), by
      rw [Sum.elim_injective]
      exact ⟨b.site.injective, Function.Embedding.injective _,
        fun i j => (h ⟨i,rfl⟩).2 j⟩⟩
  have hp : (fun i => g.perm (f i).2) = Sum.elim b.p (fun _ => false) :=
    funext fun i => by
      cases i with
      | inl i => rfl
      | inr j => exact T.fresh j (p j)
  have hc : (fun i => (g.v (f i).2).2) = Sum.elim b.c (s.b.c ∘ T.pick p) :=
    funext fun i => by cases i <;> rfl
  refine ⟨⟨f, by rw [hp,hc]; exact b.stack.plus _⟩, fun _ => rfl, ?_, fun _ => rfl⟩
  rintro _ ⟨i|i, rfl⟩
  · exact (h ⟨i,rfl⟩).1
  · exact ⟨_, rfl⟩

variable {T p} {c : Book g A.pos (m.plus A)}


lemma reserve_opp (hc : b.Into c (.plus ..))
    (fresh : ∀ i, c.site (.inr i) = s.b.site (T.pick p i))
    {q} (h : b.support ⊆ T.clear q) (ne : ∀ i, p i ≠ q i) :
    c.support ⊆ T.clear q := by
  rintro _ ⟨a|a, rfl⟩
  · exact h ⟨a, (hc a).symm⟩
  · rw [fresh]
    exact clears _ _ ne _

lemma reserve_anchors (hs : s.Sees c)
    (fresh : ∀ i, c.site (.inr i) = s.b.site (T.pick p i)) (i) :
    hs.step.a (.inr i) = T.pick p i :=
  s.b.site.injective ((hs.into _).trans (fresh i))

lemma reserve_play (hs : s.Sees c)
    (fresh : ∀ i, c.site (.inr i) = s.b.site (T.pick p i)) :
    (sndA ..).trans hs.showing.a = T.play p :=
  Function.Embedding.ext fun i => congrArg s.run.a (reserve_anchors hs fresh i)

lemma reserve_cross (hc : b.Into c (.plus ..)) (hs : s.Sees c)
    (fresh : ∀ i, c.site (.inr i) = s.b.site (T.pick p i)) :
    c.X.toBlocks₁₂ = b.aim := by
  rw [← hs.into.X, ← (hc.trans hs.into).aim]
  refine Matrix.ext fun a i => ?_
  change s.b.X _ (hs.step.a (.inr i)) = _
  rw [reserve_anchors hs fresh]
  exact T.cross i (p i) _ fun e => by
    cases hs.step.a.injective (e.trans (reserve_anchors hs fresh i).symm)

variable (T p)

lemma report {V : Voice D} (v : V.Priced) (h : b.support ⊆ T.clear p)
    (r : V.Air A) (t : ℝ) (J : CutTilt (Rule m E)) (hj : J.Uses D.Formula) :
    V.report (T.sees p h).showing r (T.play p) t J =
      V.price b.X (b.aim * V.col r) t J := by
  obtain ⟨c,hc,hs,fresh⟩ := T.reserve p h
  have e : c.X.toBlocks₁₁ = b.X := hc.X
  rw [← e, ← reserve_cross hc hs fresh, v.consistent J r t hs.showing hj c.legal hs.here,
    Voice.tune, reserve_play hs fresh, hs.showing_mono hc]

end Session.Twin
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
