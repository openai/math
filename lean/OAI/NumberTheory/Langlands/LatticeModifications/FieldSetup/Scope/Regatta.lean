module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Marina
public import OAI.NumberTheory.Langlands.LatticeModifications.Keel
public import OAI.NumberTheory.Langlands.LatticeModifications.Native

/-!
# Neutral scalar regatta
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope


open MGL Tags.String Tori

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}


open Gale Rig

namespace Mast

variable {a : l.Mast} {z : S.Timbre p}

/-- Same as the aligned tests, but not requiring alignment data for the
definition. We use pole 1 to transfer to Updraft. -/
structure Tests (u : a.U z) (k : ℕ) (r C : ℝ) : Prop where
  lower (d : AutoSpace S.n F) (hd : d ∈ Rig.levels S k) :
    ∃ b, ∀ x : a.String z, x.Bounded k → b ≤ u d x
  shift (d : AutoSpace S.n F) (x : a.String z) (j : l.J) :
    u (l.view d (1,j,1)) ((a.cue z).shift j⁻¹ x) = u d x
  arc (d : AutoSpace S.n F) (hd : d ∈ Rig.levels S k)
    (X : Sheet p) (g : (a.scene z).Path X.A)
    (b : ℝ) (hr : b ≤ r) (hg : g.Harbor b k) (hsz : g.tune.Size b)
    (hx : ∀ s, (g.strings s ()).Bounded k)
    (t : X.Pt) (ht : (g.evalTune t).Size 0) :
    Majorant X (fun s => u d (g.strings s ())) t (C*b)

lemma Tests.weaken {u : a.U z} {k m : ℕ} {r C : ℝ} (h : Tests u k r C) (hle : m ≤ k) :
    Tests u m r C where
  lower d hd := (h.lower d ((Rig.levels S).subset hle hd)).imp fun _ hb x hx =>
    hb x (hx.weaken (by exact_mod_cast hle))
  shift := h.shift
  arc d hd X g b hr hg hsz hx :=
    h.arc d ((Rig.levels S).subset hle hd) X g b hr (hg.mono le_rfl hle) hsz
      (fun s => (hx s).weaken (by exact_mod_cast hle))

/-- At any central string of tags, find an approximately anchoring
string, and nearby, low lifts in that box having cost close to
minimal on their chart-component in any fixed tier. -/
def Afloat (a : l.Mast) : Prop :=
  ∀ z₀, ∃ x₀ : a.String z₀, ∃ δ : ℝ, ∀ C : ℝ, 0 ≤ C → ∃ K : ℝ,
  ∀ n : ℕ, ∃ m : ℕ, ∀ h : ℕ, ∃ L : ℕ, ∀ z, TagSynch δ z₀ z →
  ∀ (u : a.U z), Tests u L 1 C →
  ∀ d ∈ Rig.levels S n, ∀ x : a.String z, x.Bounded n →
    ∃ e ∈ Rig.levels S m, ∃ y : a.String z, y.Bounded m ∧ Synch 1 x₀ y ∧
      ∃ b ≤ u d x, u e y ≤ b + K ∧
        ∀ y' : a.String z, y'.Bounded h → y'.spirit = y.spirit → b - K ≤ u e y'

end Mast

variable {a : l.Rig} {z : S.Timbre p} {k : ℕ} {r C : ℝ}

lemma Mast.Tests.rig {u : a.mast.U z} (h : Mast.Tests u k r C) :
    Rig.Tests (a := a) u k r C :=
  ⟨h.lower, h.shift, h.arc⟩

lemma Rig.Tests.mast {u : a.U z} (h : Rig.Tests u k r C) :
    Mast.Tests (a := a.mast) u k r C :=
  ⟨h.lower, h.shift, h.arc⟩

class MastAPI (l : S.Scope p) : Prop where
  afloat (hs : S.Strong p) (a : l.Mast) : a.Afloat

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
