module

public import OAI.NumberTheory.Langlands.LatticeModifications.Net
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll

/-!
# Through-depth anchor loss across orientation switches
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
open Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q : l.Quake} {c : ℝ}


lemma Pair.often_anchor (x : q.Pair) (d : ℝ) :
    ∀ᶠ t in atTop, x.Anchored d t := by
  have := tilt_separable p
  exact eventually_all.mpr fun _ => Tags.String.often_anchor _ _

lemma Toll.anchor_across (hq : q.Toll c) (d : ℝ) (s : Bool) (n : ℕ) :
    ∀ᶠ m in atTop, ∀ x : q.Pair,
      (x.string s).Anchored (d+c) n → x.Anchored d m := by
  have := tilt_separable p
  have : ∀ᶠ m in atTop, ∀ t, ∀ x : q.Pair, (x.string s).Anchored (d+c) n →
      (x.string t).Anchored d m :=
    eventually_all.mpr fun t => Tags.String.anchor_move _ _
      (fun x y => hq.synch_same x y s t) n
  exact this.mono fun _ h x hx t => h t x hx

lemma Open.anchor_across (hq : q.Open) (d : ℝ) :
    ∃ D ≥ d, ∀ (s : Bool) (n : ℕ), ∀ᶠ m in atTop, ∀ x : q.Pair,
      (x.string s).Anchored D n → x.Anchored d m := by
  obtain ⟨_,h⟩ := hq.toll
  exact ⟨_, le_add_of_nonneg_right h.1, h.anchor_across d⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
