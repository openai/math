module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Capture
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
public import OAI.NumberTheory.Langlands.ULPlan.Total
public import OAI.NumberTheory.Langlands.ULPlan.Sub
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-!
# Voting in year families
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open scoped Ac
open Filter Topology

structure Table (I : Type) where
  U : UFrame I
  H : I → Heart
  X : ∀ i, (H i).C

namespace Table

variable [Serre.Available.{0}] {I : Type} (t : Table I)

abbrev plan := Heart.plan t.U t.H
abbrev Ok := t.plan.ok t.X
abbrev total := t.plan.totalObj t.X
abbrev Domain := ∀ i, Sb (t.X i)
abbrev Result := Sb t.total

def vote (p : t.Domain) : t.Result := by
  classical
  exact if h : t.Ok then
    (t.plan.totalIso t.X h).hom.pull (t.plan.sub _ p)
  else ⊥

lemma vote_eq (h : t.Ok) (p : t.Domain) :
    t.vote p = (t.plan.totalIso t.X h).hom.pull (t.plan.sub _ p) := dite_eq_left h

lemma push (h : t.Ok) (p : t.Domain) :
    (t.plan.totalIso t.X h).hom.push (t.vote p) = t.plan.sub _ p := by
  rw [vote_eq t h, (t.plan.totalIso t.X h).hom_epic.push_pull]

lemma surjective (h : t.Ok) : Function.Surjective t.vote := by
  intro r
  obtain ⟨p, e⟩ := t.plan.sub_surjective _ ((t.plan.totalIso t.X h).hom.push r)
  exact ⟨p, (t.plan.totalIso t.X h).hom_monic.push_injective ((t.push h p).trans e)⟩

lemma top (h : t.Ok) : t.vote ⊤ = ⊤ := by
  rw [t.vote_eq h, t.plan.sub_top', Mor.pull_top]

lemma inf (h : t.Ok) (p q : t.Domain) :
    t.vote (p ⊓ q) = t.vote p ⊓ t.vote q := by
  rw [t.vote_eq h, t.vote_eq h p, t.vote_eq h q, ← Mor.pull_inf, ← t.plan.sub_inf]
  rfl

lemma infs (h : t.Ok) {D : Type*} (s : Finset D) (p : D → t.Domain) :
    t.vote (s.inf p) = s.inf (fun d => t.vote (p d)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Finset.inf_empty, t.top h]
  | insert _ _ _ ih => rw [Finset.inf_insert, Finset.inf_insert, t.inf h, ih]

lemma mint (h : t.Ok) (p : t.Domain) :
    Tendsto (fun i => rk (p i)) t.U.f (𝓝 (rk (t.vote p))) := by
  rw [Sb.rk_eq, ← (len _).sb_push_monic (t.plan.totalIso _ h).hom_monic, t.push]
  exact (t.U.ranked_transfers (fun i => (t.H i).C)).sb (t.plan.obj _ h) p

lemma merit (h : t.Ok) (p q : t.Domain) :
    Tendsto (fun i => gap (p i) (q i)) t.U.f (𝓝 (gap (t.vote p) (t.vote q))) := by
  rw [gap, ← t.inf h]
  exact (t.mint h p).sub (t.mint h (p ⊓ q))

lemma price (h : t.Ok) (p : t.Domain) :
    Tendsto (fun i => gap ⊤ (p i)) t.U.f (𝓝 (gap ⊤ (t.vote p))) := by
  rw [← t.top h]
  exact t.merit h ⊤ p

lemma resonance (h : t.Ok) (p q : t.Domain) :
    Tendsto (fun i => rdist (p i) (q i)) t.U.f (𝓝 (dist (t.vote p) (t.vote q))) := by
  rw [dist_eq_rdist]
  exact (t.merit h p q).add (t.merit h q p)

lemma charge (h : t.Ok) (p q : t.Domain) (r : ℝ) :
    Charge t.U.f p q r ↔ dist (t.vote p) (t.vote q) ≤ r := by
  constructor
  · rintro ⟨_, b, e⟩
    exact le_of_tendsto_of_tendsto (t.resonance h p q) b e
  · exact fun e => (Cost.of_tendsto (t.resonance h p q)).relax e

lemma agrees (h : t.Ok) (p q : t.Domain) :
    Charge t.U.f p q 0 ↔ t.vote p = t.vote q := by
  rw [t.charge h, ← dist_eq_zero, le_antisymm_iff]
  simp

lemma congr (h : t.Ok) {p q : t.Domain}
    (e : ∀ᶠ i in t.U.f, p i = q i) : t.vote p = t.vote q := by
  apply (t.agrees h p q).mp
  refine (Cost.const _).smaller ?_
  filter_upwards [e] with i e
  rw [e, rdist_self]

end Table

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
