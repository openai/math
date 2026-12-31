module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Vapor
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.UltraFunctional

/-!
# Pullback of limit charges

`FlightPlan.via_limit`: identifies `read` through literal pullback.

`FlightPlan.reaches`: the actual limit charge exists (also unique),
bounded at the same rate.

This works for uniformly bounded charges. Thus:
* `Gets`, in a direction space `dir`, by `vector_of_dir`, `Vector.charge`
  (`../../Calibration/Directions`).
* `Fast` by `Ignited.pricing`.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Calibration DG _root_.CategoryTheory _root_.Filter
open scoped Topology

set_option autoImplicit false

variable {D : TriCat.{0}} {P : Price D} {χ : D → ℝ}

lemma Ignited.pricing {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] {S : ActionA D.ac A}
    (h : Ignited S P χ) :
    IsCharge χ ∧ Bound P χ 2 := by
  obtain ⟨Q, _, m, _, e⟩ := h
  rw [← funext e]
  exact ⟨fun _ _ _ t => congrArg Complex.re (Q.add t),
    fun X => (Complex.abs_re_le_norm _).trans ((Q.norm_Z_le_mass X).trans (m X).1)⟩

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]

/-- Real limit charge. -/
structure Landfall (K : BUP U C) (w : ∀ i, (C i).triCat → ℝ)
    (ψ : K.cat.triCat → ℝ) : Prop where
  charge : IsCharge ψ
  lim (X : K.pre.Obj) (Y : K.cat.triCat) (e : K.ob X ≅ Y) :
    Tendsto (fun i => w i (X.val i)) U.f (𝓝 (ψ Y))

namespace FlightPlan

variable [BUP.Law] [U.CI] {K : BUP U C} {q : BUP.Prices C} (a : FlightPlan P K q)
    {w : ∀ i, (C i).triCat → ℝ} {ψ φ : K.cat.triCat → ℝ}

lemma via_limit (h : Landfall K w ψ) :
    a.read χ w ↔ χ = ψ ∘ a.acc.untri.obj := by
  constructor
  · intro r
    funext Y
    obtain ⟨X, ⟨e⟩⟩ := a.matchPrice.valid.exists_rep (a.acc.untri.obj Y)
    exact tendsto_nhds_unique (r Y X ⟨e.symm⟩) (h.lim _ _ e)
  · rintro rfl Y X ⟨e⟩
    exact h.lim _ _ e.symm

lemma charge (h : Landfall K w ψ) (r : a.read χ w) : IsCharge χ := by
  rw [(a.via_limit h).mp r]
  exact fun _ _ _ t => h.charge (t.map a.display.exact)

include a in
lemma unique (h : Landfall K w ψ) (k : Landfall K w φ) : ψ = φ := by
  funext Y
  obtain ⟨X, ⟨e⟩⟩ := a.matchPrice.valid.exists_rep Y
  exact tendsto_nhds_unique (h.lim _ _ e) (k.lim _ _ e)

lemma reaches {B : ℝ} (c : ∀ i, IsCharge (w i))
    (b : ∀ i, Bound (q i) (w i) B) :
    ∃ ψ, Landfall K w ψ ∧ Bound (K.nowPrice q a.matchPrice.priced) ψ B :=
  let d := a.matchPrice.descends (k := B) (.of_forall c) (.of_forall b)
  ⟨_, ⟨d.isCharge, fun _ _ => d.tendsto_of_iso⟩, d.bound a.matchPrice (.of_forall b)⟩

end FlightPlan
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
