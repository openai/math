module

public import OAI.NumberTheory.Langlands.PNT.Element
public import OAI.NumberTheory.Langlands.PNT.PNTSharpChebotarev
import OAI.NumberTheory.Langlands.PNT.Consequences

/-!
Class functions: weights on `FinPlace F` evaluating a function of arithmetic
Frobenius. We don't assume conjugacy invariance explicitly; one simply proves
the evaluation gives the right value for all places above.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PNT
open Finset Module

variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [IsGalois F K]

/-- Evaluation consistent on ordinary degree-one places, arbitrary (possibly
omitted) choice elsewhere. -/
structure Samples [Zero E] (s : Finset Nat.Primes) (f : Gal(K/F) → E) (w : FinPlace F → E) :
    Prop where
  eq : ∀ v : FinPlace F, v.q = v.p.val → v.Unram K → v.p ∉ s →
    ∀ u : FinPlace K, u.restrict (algebraMap F K) = v → w v = f (u.arFrob F)
  range : ∀ v, w v = 0 ∨ w v ∈ Set.range f

lemma Samples.all [Zero E] {f : Gal(K/F) → E} {w : FinPlace F → E}
    (hw : ∀ u : FinPlace K, w (u.restrict (algebraMap F K)) = f (u.arFrob F)) :
    Samples ∅ f w where
  eq _ _ _ _ u hu := hu ▸ hw u
  range v := by
    obtain ⟨u, rfl⟩ := FinPlace.restrict_surjective (algebraMap F K) v
    exact Or.inr ⟨_, (hw u).symm⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Finset Nat.Primes} {f : Gal(K/F) → E} {w : FinPlace F → E}

lemma Samples.models (hw : Samples s f w) :
    ∃ wt : Gal(K/F) → FinPlace F → ℝ,
      (∀ g, ElementModel s g (wt g)) ∧ ∀ v, w v = ∑ g, wt g v • f g := by
  classical
  let good (v : FinPlace F) := v.q = v.p.val ∧ v.Unram K ∧ v.p ∉ s
  have h (v : FinPlace F) :
      ∃ p : Gal(K/F) → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1 ∧
        (good v → p g = elementWeight g v)) ∧ w v = ∑ g, p g • f g := by
    by_cases hv : good v
    · refine ⟨fun g => elementWeight g v, fun g =>
        ⟨elementWeight_nonneg g v, elementWeight_le_one g v, fun _ => rfl⟩, ?_⟩
      symm
      calc
        _ = ∑ g : Gal(K/F), elementWeight g v • w v := by
          refine sum_congr rfl fun g _ => ?_
          by_cases hg : elementWeight g v = 0
          · simp [hg]
          · obtain ⟨u, hu, rfl⟩ := exists_of_elementWeight_ne_zero hg
            rw [hw.eq v hv.1 hv.2.1 hv.2.2 u hu]
        _ = w v := by rw [← sum_smul, sum_elementWeight, one_smul]
    rcases hw.range v with hz | ⟨g, hg⟩
    · exact ⟨fun _ => 0, by simp [hv, hz]⟩
    · refine ⟨fun g' => if g = g' then 1 else 0, ?_, ?_⟩
      · intro g'
        dsimp only
        split <;> simp [hv]
      · simp [ite_smul, hg]
  choose p hp he using h
  exact ⟨fun g v => p v g, fun g => ⟨fun v => (hp v g).1, fun v => (hp v g).2.1,
    fun v a b c => (hp v g).2.2 ⟨a,b,c⟩⟩, he⟩

variable {r : Rate}

theorem ChebotarevLaw.samples (h : ChebotarevLaw r) (hw : Samples s f w) :
    HasPrimeLaw r (ideals F) w ((finrank F K : ℝ)⁻¹ • ∑ g, f g) := by
  obtain ⟨wt, hm, he⟩ := hw.models
  exact HasPrimeLaw.combine (fun g => h.model (hm g)) f he

theorem Samples.sharp [SharpChebotarev] (hw : Samples s f w) :
    Sharp (ideals F) w ((finrank F K : ℝ)⁻¹ • ∑ g, f g)
      (chebCost K s * finrank ℚ F * ∑ g, ‖f g‖) := by
  obtain ⟨wt, hm, he⟩ := hw.models
  exact Sharp.combine (fun g => (hm g).sharp) f he

theorem ChebotarevLaw.eval (h : ChebotarevLaw r) (f : Gal(K/F) → E)
    (hw : ∀ u : FinPlace K, w (u.restrict (algebraMap F K)) = f (u.arFrob F)) :
    HasPrimeLaw r (ideals F) w ((finrank F K : ℝ)⁻¹ • ∑ g, f g) :=
  h.samples (.all hw)

end OAI.NumberTheory.Langlands.PNT
