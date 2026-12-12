module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Tensor
public import OAI.NumberTheory.Transcendence.Deep.Lisse.Near

/-!
# Generators of a sheaf module

A family in a sheaf module indexed by an auxiliary sheaf generates
the module if its stalkwise span is the top submodule. We package this
property (and well-definedness) as `ModSh.Generates`, and show how it
allows testing the sheaf map condition for linear and bilinear maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh

open scoped TensorProduct

variable {X : Site} {R : RingSh X} {M : ModSh R}
  {A : X.pt → Type*} {a : Sheets A} {g : ∀ p, A p → M p}

structure Generates (M : ModSh R) (a : Sheets A) (g : ∀ p, A p → M p) : Prop where
  good : a.Map M.sheets g
  span (p : X.pt) : Submodule.span (R p) (Set.range (g p)) = ⊤

namespace Generates

lemma of_surjective (hg : a.Map M.sheets g) (hs : ∀ p, Function.Surjective (g p)) :
    Generates M a g :=
  ⟨hg, fun p ↦ by rw [Set.range_eq_univ.mpr (hs p), Submodule.span_univ]⟩

lemma self (M : ModSh R) : Generates M M.sheets (fun _ x ↦ x) :=
  of_surjective (.id _) (fun _ ↦ Function.surjective_id)

lemma pull {Y : Site} (hg : Generates M a g) (f : Geom Y X) :
    Generates (f.pullMod M) (f.pullSheets a) (fun q ↦ g (f q)) :=
  ⟨f.pull_map hg.good, fun _ ↦ hg.span _⟩

lemma map_sl_iff {S : RingSh X} (hg : Generates M a g)
    (N : ModSh S) (σ : R.Hom S) (u : ∀ p, M p →ₛₗ[σ p] N p) :
    M.sheets.Map N.sheets (fun p ↦ u p) ↔
      a.Map N.sheets (fun p x ↦ u p (g p x)) :=
  ⟨fun h ↦ h.comp hg.good, M.map_of_span N σ u hg.good hg.span⟩

lemma map_iff (hg : Generates M a g) (N : ModSh R) (u : ∀ p, M p →ₗ[R p] N p) :
    M.sheets.Map N.sheets (fun p ↦ u p) ↔
      a.Map N.sheets (fun p x ↦ u p (g p x)) :=
  hg.map_sl_iff N (RingSh.Hom.id R) u

lemma map_pull_iff (hg : Generates M a g) {Y : Site} {S : RingSh Y} {f : Geom Y X}
    (N : ModSh S) (σ : RingSh.Map f R S) (u : ∀ p, M (f p) →ₛₗ[σ p] N p) :
    (f.pullSheets M.sheets).Map N.sheets (fun p ↦ u p) ↔
      (f.pullSheets a).Map N.sheets (fun p x ↦ u p (g (f p) x)) :=
  (hg.pull f).map_sl_iff N σ.toHom u

variable {N : ModSh R} {B : X.pt → Type*} {b : Sheets B} {k : ∀ p, B p → N p}

lemma tensor (hg : Generates M a g) (hk : Generates N b k) :
    Generates (M.tensor N) (a.prod b)
      (fun p x ↦ g p x.1 ⊗ₜ[R p] k p x.2) where
  good _ _ h := map₂_tmul M N (hg.good h.1) (hk.good h.2)
  span p := by
    have e := Submodule.map₂_span_span (R p) (TensorProduct.mk (R p) (M p) (N p))
      (Set.range (g p)) (Set.range (k p))
    rw [Set.image2_range, hg.span, hk.span, TensorProduct.map₂_mk_top_top_eq_top] at e
    exact e.symm

lemma tmul (M : ModSh R) (N : ModSh R) :
    Generates (M.tensor N) (M.sheets.prod N.sheets) (fun p x ↦ x.1 ⊗ₜ[R p] x.2) :=
  (self M).tensor (self N)

lemma map₂_iff (hg : Generates M a g) (hk : Generates N b k)
    (P : ModSh R) (u : ∀ p, M p →ₗ[R p] N p →ₗ[R p] P p) :
    M.sheets.Map₂ N.sheets P.sheets (fun p x y ↦ u p x y) ↔
      a.Map₂ b P.sheets (fun p x y ↦ u p (g p x) (k p y)) := by
  have e := (hg.tensor hk).map_iff P (fun p ↦ TensorProduct.lift (u p))
  rw [tensor_map_iff] at e
  simp only [TensorProduct.lift.tmul] at e
  exact e.trans ⟨Sheets.Map.curry, Sheets.Map₂.uncurry⟩

end Generates

end OAI.NumberTheory.Transcendence.ModSh
