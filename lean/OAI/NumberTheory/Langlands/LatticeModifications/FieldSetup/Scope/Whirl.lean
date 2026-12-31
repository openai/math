module

public import OAI.NumberTheory.Langlands.LatticeModifications.Updraft
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Stem

/-!
# Whirl criterion

A variant of Updraft for the toric application.
We allow an arbitrary small local shift **after** choosing the new label.
This is useful when sweeping at changing tags during a lag: we can still
reduce to a finite menu of labels. The shift tolerance and precision
requested of the tags may depend on the depth multiple, but not the
physical width.

The forecast budget and tier requested must be fixed before this multiple
(itself chosen from microscope data).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Gale Tori Filter _root_.Topology Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {Z : Finset ℕ}

namespace Nest

variable (t : l.Nest)

def Whirls (h : t.Ready) (z₀ : S.Timbre p) (w : Arrays S Z)
    (k : Z) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ P > 0, ∃ N m, ∀ κ : ℝ, ∃ L r : ℝ, ∃ U ∈ 𝓝 (1 : l.J),
    ∃ list : Set (Stave S.aux ℤ), list.Finite ∧
    ∀ v : Venue l (fun _ => t.shape), TagSynch r z₀ (v.tag k) →
    ∀ rain allowed H, L ≤ H →
      Forecast v Z rain allowed w H P ε N →
    ∀ a, ClimateAt rain allowed ε n N a →
    ∃ e ∈ S.levels m, ∃ B ∈ list, ∀ j ∈ U, ∃ b : v.Pose Z,
      b.Tier m ∧ b.offset = a.offset ∧ (b.pair k).label = e ∧
      rain b ≤ rain a + 4 * ε * H ∧
      ∀ s, Synch (κ * H) ((b.pair k).string s)
        ((v.quake k).shift j ((t.pose h (v.tag k) B e).string s))

end Nest

def Whirling (l : S.Scope p) : Prop :=
  ∀ {Z} (t : l.Nest) (h : t.Ready) (z₀ : S.Timbre p), (t.cue z₀).Open → t.Halo z₀ →
    ∀ (w : Arrays S Z) (k : Z), (∀ i : Z, i = k) →
      ∀ n, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, t.Whirls h z₀ w k n ε

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
