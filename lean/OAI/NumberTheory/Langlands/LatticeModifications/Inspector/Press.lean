module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Theatre.Score
public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Meet

/-!
# Score wages from joint printing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {I : Type} {U : UFrame I}

open Emolument Filigree

variable {y : ℕ → S.QuakeShape}

open Theatre

variable {T : Theatre h U y} {G : Legend.Patch l} {e : T.Exposure}
  {α : Type} [Fintype α] {g : Rise l Unit} {a : α → District g} {z : ℚ}

namespace Theatre.Score
variable (s : Score e G a z)

abbrev raw (k : α) (n : ℕ+) : PIT.Plate e.shot.lamps :=
  (s.piece k).vigil.raw ((s.piece k).pages n)

/-- Wide raw coupon cross-issue. -/
def Crosses : Prop :=
  ∀ n : ℕ+, ∀ᶠ i in U.f, ∀ b, s.vigil.Seen i b →
    (s.vigil.raw (s.stack n)).cut i b =
      (Union.meet Finset.univ fun k => s.raw k n).cut i b

end Theatre.Score

/-- Joint wage printing seam on any warranty exposure. -/
structure Press (h : m.Warranty s l H) : Prop where
  run {I : Type} {U : UFrame I} {y : _} {T : Theatre h U y}
      {α : Type} [Fintype α] {g : Rise l Unit} {a : α → District g} {z : ℚ}
      {G : Legend.Patch l} {e : T.Exposure} (s : Theatre.Score e G a z) :
    s.vigil.Painted → s.Hits ∧ s.Crosses

/-! Below some elementary facts for score prices. -/

namespace Theatre.Score

omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] in
private lemma bounded {f : α → ℝ} {M : ℝ} (pos : 0 ≤ M)
    (h : ∀ k, f k ∈ Set.Icc 0 M) : (⨆ k, f k) ∈ Set.Icc 0 M := by
  cases isEmpty_or_nonempty α with
  | inl _ => simpa
  | inr ha =>
    let k := Classical.choice ha
    exact ⟨(h k).1.trans (le_ciSup (Set.finite_range f).bddAbove k),
      ciSup_le fun k => (h k).2⟩

omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] in
private lemma supremum_le {f g : α → ℝ} (le : f ≤ g) :
    (⨆ k, f k) ≤ ⨆ k, g k := by
  cases isEmpty_or_nonempty α with
  | inl _ => exact le_of_eq (by rw [Subsingleton.elim f g])
  | inr _ =>
    exact ciSup_le fun k => (le k).trans (le_ciSup (Set.finite_range g).bddAbove k)

variable (s : Score e G a z)

lemma bounds (n : ℕ+) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ k, (s.piece k).ceiling n ≤ M) ∧
      ∀ A i x, s.prices n A i x ∈ Set.Icc 0 M := by
  obtain ⟨b,h⟩ := (Set.finite_range fun k => (s.piece k).ceiling n).bddAbove
  have le : ∀ k, (s.piece k).ceiling n ≤ max b 0 :=
    fun k => (h ⟨k,rfl⟩).trans (le_max_left ..)
  refine ⟨max b 0, le_max_right .., le, fun A i x => bounded (le_max_right ..) fun k => ?_⟩
  have w := (s.piece k).bound n
  exact ⟨w.2.1 _, (w.2.2 _).trans (le k)⟩

lemma rises (f : s.Hits)
    (mono : ∀ k, Rises e (s.piece k).P (s.piece k).prices (s.piece k).pages) :
    Rises e s.P s.prices s.stack :=
  ⟨f.earns, fun A sl _ _ le i x =>
    supremum_le fun k => (mono k).2 A sl le i x⟩

lemma inside (f : s.Hits) (n) :
    ∀ᶠ i in U.f, ∀ A, s.vigil.Seen i A →
      s.stack n (s.vigil.year i) A.pay i ≤ native s.vigil.k A.pay i :=
  let ⟨_,h⟩ := f n
  h.prints.mono fun i p _ see => (p _ see.enrolled).2.1 i

end Theatre.Score

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
