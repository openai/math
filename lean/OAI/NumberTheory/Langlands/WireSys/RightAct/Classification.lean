module

public import OAI.NumberTheory.Langlands.WireSys.RightAct.ClassifyAct
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-!
# Classification package
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


universe u

variable {C : Ac.{u}} [Tensor C] {R S : WireSys C} {X : C}

namespace RightAct

open MeasureTheory.Langlands

attribute [local instance 90] polishSpace_of_lc

variable {K : Type} [Group K] [TopologicalSpace K]

/-- Classification laws for cocycles. See `Classifies`, `classification_iff`. -/
structure Classification (a : S.RightAct K) (e : R.Emb S) : Prop where
  range : e.range = a.fix Set.univ
  continuous : a.IsContinuous
  independent : S.Independent
  attained : S.Attained
  attained_src : R.Attained
  classes {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [CompactSpace G] [T2Space G] [SecondCountableTopology G]
        [MeasurableSpace G] [BorelSpace G] :
    e.Classifies (a.HasDeck (G := G))

variable {a : S.RightAct K} {e : R.Emb S}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem HasDeck.hasLabel_iff {u : S.Label X G} {φ : K →ₜ* G} (h : a.HasDeck u φ)
    (hx : 0 < S.mass X) (s : Set K) :
    (a.fix s).HasLabel u ↔ s ⊆ (φ.ker : Set K) := by
  constructor
  · intro hu k hk
    have H : (a.act k).label u = u := Meter.ext fun D _ => hu D k hk
    have : Nontrivial (S.pred X) := ⟨⊥,⊤, fun e => by
      rw [← rk_top, ← e, S.rk_bot] at hx; exact lt_irrefl _ hx⟩
    rw [h k] at H
    have he : (φ k)⁻¹ = 1 := u.shift_injective (H.trans (Meter.shift_one u).symm)
    exact inv_eq_one.mp he
  · intro hs D k hk
    have hk' : φ k = 1 := hs hk
    have he := h k
    rw [hk', inv_one, Meter.shift_one] at he
    exact congrArg (Meter.cell · D) he

/-- Cocycles classified by conjugacy classes of homomorphisms: relation. -/
def Represents (a : S.RightAct K) (e : R.Emb S) (p : R.Label (X ⊗ₒ X) G)
    (φ : K →ₜ* G) : Prop :=
  ∃ u, S.Splits X (e.label p) u ∧ a.HasDeck u φ

namespace Classification

variable (hc : a.Classification e) {Y : C} {p : R.Label (X ⊗ₒ X) G} {q : R.Label (Y ⊗ₒ Y) G}
include hc

theorem represents (hp : R.IsCocycle X p) : ∃ φ, a.Represents e p φ := by
  obtain ⟨u,hu⟩ := hc.classes.splits hp
  obtain ⟨φ,h⟩ := hc.classes.total ⟨_,hp,hu⟩
  exact ⟨φ,u,hu,h⟩

theorem realizes (φ : K →ₜ* G) : ∃ X p, R.IsCocycle X p ∧ a.Represents e p φ := by
  obtain ⟨X,u,⟨p,hp,hu⟩,h⟩ := hc.classes.realizes φ
  exact ⟨X,p,hp,_,hu,h⟩

theorem classification_iff (hp : R.IsCocycle X p) (hq : R.IsCocycle Y q)
    {φ ψ} (h : a.Represents e p φ) (k : a.Represents e q ψ) :
    (∃ r, R.Connects X Y p q r) ↔ ∃ g, ∀ k, φ k * g = g * ψ k := by
  have := hc.attained
  have := hc.attained_src
  have := hc.independent
  obtain ⟨u,hu,du⟩ := h
  obtain ⟨v,hv,dv⟩ := k
  exact hc.classes.iff_exists hp hq hu hv du dv

theorem splitting_level (hp : R.IsCocycle X p) {φ} (h : a.Represents e p φ)
    {u} (hu : S.Splits X (e.label p) u) (s : Set K) :
    (a.fix s).HasLabel u ↔ s ⊆ (φ.ker : Set K) := by
  obtain ⟨ψ,d⟩ := hc.classes.total ⟨_,hp,hu⟩
  obtain ⟨g,hg⟩ := (hc.classification_iff hp hp h ⟨u,hu,d⟩).mp
    ⟨_,hp.triangle,hp.triangle⟩
  have eq : (ψ.ker : Set K) = φ.ker := by
    ext k
    change ψ k = 1 ↔ φ k = 1
    rw [← mul_right_inj (a := g), ← hg, mul_one, mul_eq_right]
  rw [d.hasLabel_iff ((e.mass_eq X) ▸ hp.pos), eq]

end Classification
end RightAct
end OAI.NumberTheory.Langlands.WireSys
