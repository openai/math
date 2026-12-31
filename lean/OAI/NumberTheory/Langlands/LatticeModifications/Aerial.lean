module

public import OAI.CategoryTheory.Langlands.PrefArrow
public import OAI.NumberTheory.Langlands.LatticeModifications.Sound.SoundRAM
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusCapsule

/-!
# Aerials: microscopic windows on bundles

Bundles with positive rank-unit gauge; always use a common viewport.
A split here allows arbitrary splitting arrow into the tensor product;
the rank units needn't satisfy a product rule.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open scoped Ac
universe u

variable {I : Type u} {U : UFrame I}

structure Aerial (C : I → Ac.{0}) [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] where
  bundle : ∀ i, FB (C i)
  unit : I → ℝ
  unit_pos (i) : 0 < unit i

namespace Aerial

open CategoryTheory.Langlands

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    (X Y Z : Aerial C) (v : Viewport U)

abbrev sound : Sound U := ⟨v.width, X.unit, v.width_pos, X.unit_pos⟩

abbrev bus (i) := win (v.W i) (X.bundle i)

variable [∀ i, Measured (C i)] [Serre.Available.{u}]

abbrev base := (X.sound v).base (X.bus v)
abbrev shutter := (X.sound v).shutter (X.bus v)
abbrev Pic := Snapshot (X.shutter v)
abbrev sub := (X.sound v).sub (X := X.bus v)

variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]

/-- Split of aerials. -/
structure Sends where
  send (i) : Mor (Z.bundle i) (X.bundle i ⊗ₒ Y.bundle i)

namespace Sends

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  {X Y Z} (s : Sends X Y Z)

def raw (i) : RAM (Sb (X.bus v i))ᵒᵈ (Sb (Y.bus v i))ᵒᵈ (Sb (Z.bus v i))ᵒᵈ :=
  (prefArrow (v.W i) (s.send i)).staram

def split : SnapSplit (X.shutter v) (Y.shutter v) (Z.shutter v) where
  ram := (X.sound v).ram (Y.sound v) (Z.sound v) (s.raw v)
  balanced t := RAM.ultraDual_balanced (X.base v) (Y.base v) (Z.base v) (s.raw v)
    (fun i => tau (v.width i * t) (X.bus v i))
    (fun i => tau (v.width i * t) (Y.bus v i))
    (fun i => tau (v.width i * t) (Z.bus v i))
    (fun _ => ⟨fun _ _ _ => Mor.staram_tau_left _ _ _ _ _,
      fun _ _ _ => Mor.staram_tau_right _ _ _ _ _⟩)

lemma closed [U.CI] : (s.split v).Closed := by
  intro x y z h
  refine (X.sound v).test_closed (Y.sound v) (Z.sound v) (s.raw v) fun ε he => ?_
  obtain ⟨a, b, c, h₁, h₂, h₃, h₄⟩ := h (ε/2) (half_pos he)
  refine ⟨a.val, b.val, c.val, h₁, ?_, ?_, ?_⟩
  all_goals
    rw [← Snapshot.ofReal_gap, ENNReal.ofReal_lt_ofReal_iff he]
    exact lt_of_le_of_lt (by assumption) (half_lt_self he)

end Sends

end Aerial

section Capsule

variable [GenericKit.{0}] {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)] {sites : I → Type*}

def Capsule.aerial (c : Capsule C sites) : Aerial C :=
  ⟨c.bundle, c.unit, c.unit_pos⟩

end Capsule

end OAI.NumberTheory.Langlands.LatticeModifications
