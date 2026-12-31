module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Prices
public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Gale
public import OAI.NumberTheory.Langlands.ChargePull

/-!
# Pricing credentials through a change of venue

One slot. For use along comparisons (of pads or palettes).
This is for chambers at the same sealing mode.

* Compare Thrift on a charge with Thrift on its pullback.
* Pull back two qualifications on charges: `Frozen` and `Gale`.
* Get a price on the target that's good for any given source price
  in the tube, for use with Transplant.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open Emission Supply PIT DG Pair Illum Cryos _root_.CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]

abbrev SavedVenue (f : Starlight) (c : Seal.Mode)
    (F : Face) (i : (f.S.theme I).Pad U) :=
  (f.bare U F i.data c).venue

variable (f : Starlight) (c : Seal.Mode) (a : f.S.Request)

local notation "V" => SavedVenue f c

/-- The constant-family qualification, without requesting scaled decay. -/
def Frozen (F G : Face) (i : (f.S.theme I).Pad U)
    (χ : (V F i).C.Obj → ℂ) : Prop :=
  Bora f c a F G i (TFun.id f.H) χ (fun _ => χ) ∧ (TFun.id f.H).HC

/-- Composable pricing credential. -/
structure Winter (F₀ F G : Face) (i₀ i : (f.S.theme I).Pad U)
    (g : (V F₀ i₀).C ⟶ (V F i).C) : Prop where
  pricesBack : PricesBack (V F₀ i₀) (V F i) g
  thrift {n} {ψ : (V F i).C.triCat → ℝ} : IsCharge ψ →
    (Thrift (V F₀ i₀).P n (g.pull ψ) ↔ Thrift (V F i).P n ψ)
  gale {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    {j : TFun N f.H} {n} {χ : (V F i).C.triCat → ℂ} :
    IsCharge χ → Gale f c a F G i j χ n → Gale f c a F₀ G i₀ j (g.pull χ) n
  frozen {χ : (V F i).C.triCat → ℂ} :
    IsCharge χ → Frozen f c a F G i χ → Frozen f c a F₀ G i₀ (g.pull χ)

namespace Winter

variable {f c a} {F₀ F₁ F G : Face} {i₀ i₁ i : (f.S.theme I).Pad U}

theorem trans {g : (V F₀ i₀).C ⟶ (V F₁ i₁).C} {g' : (V F₁ i₁).C ⟶ (V F i).C}
    (h : Winter f c a F₀ F₁ G i₀ i₁ g) (k : Winter f c a F₁ F G i₁ i g') :
    Winter f c a F₀ F G i₀ i (g ≫ g') where
  pricesBack := h.pricesBack.trans k.pricesBack
  thrift t := by rw [t.pull_comp, h.thrift (t.pull g'), k.thrift t]
  gale t p := by rw [t.pull_comp]; exact h.gale (t.pull g') (k.gale t p)
  frozen t p := by rw [t.pull_comp]; exact h.frozen (t.pull g') (k.frozen t p)

variable {g : (SavedVenue f c F₀ i₀).C ⟶ (SavedVenue f c F i).C}
    (h : Winter f c a F₀ F G i₀ i g) {n : ℕ} {χ : (SavedVenue f c F i).C.triCat → ℂ}

include h

theorem thrift_cr (z : IsCharge χ) :
    Thrift (V F₀ i₀).P n (cr (g.pull χ)) ↔ Thrift (V F i).P n (cr χ) :=
  h.thrift (ψ := cr χ) fun _ _ _ e => congrArg Complex.re (z e)

theorem thrift_ci (z : IsCharge χ) :
    Thrift (V F₀ i₀).P n (ci (g.pull χ)) ↔ Thrift (V F i).P n (ci χ) :=
  h.thrift (ψ := ci χ) fun _ _ _ e => congrArg Complex.im (z e)

end Winter
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
