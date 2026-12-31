module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin.Colors.TwinColors
public import OAI.NumberTheory.Langlands.WireSys.Compact
public import OAI.NumberTheory.Langlands.RankPP.RankComplete
public import OAI.NumberTheory.Langlands.TensorMeasured
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin.TwinTriangle

/-!
# Splitting of finite cocycles implies algebraically closed scalars

Modulo formal Meter bridge.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin
open scoped Ac

@[expose] public section

structure Split {C : Ac.{0}} [Tensor C] (S : WireSys C) : Prop where
  pos (X : C) : ¬ IsZeroA X → 0 < S.mass X
  faith {X Y : C} (f : Mor X Y) : S.map f ⊤ = ⊥ → f = 0
  split {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {X} (p : S.Label (X ⊗ₒ X) G) (h : S.IsCocycle X p)
    (cells : ∀ s, ∃ f : Mor (X ⊗ₒ X) (X ⊗ₒ X), S.map f ⊤ = p.cell s) :
      ∃ u, S.Splits X p u ∧ ∀ s, ∃ (Y : C) (f : Mor Y X), S.map f ⊤ = u.cell s

class MeterBridge : Prop where
  diagonal {C : Ac.{0}} [Tensor C] (S : WireSys C) [S.Complete] [S.Independent]
    {G : Type} [Group G] [Fintype G] (h : Split S)
    {X : C} (nz : ¬ IsZeroA X)
    (p : Colors G (X ⊗ₒ X)) (q : Colors (G × G) (X ⊗ₒ X ⊗ₒ X))
    (h12 : ∀ s, S.map (q.total (Prod.fst ⁻¹' s)) ⊤ = S.ten.cyl12 X (S.map (p.total s) ⊤))
    (h23 : ∀ s, S.map (q.total (Prod.snd ⁻¹' s)) ⊤ = S.ten.lcyl X (S.map (p.total s) ⊤))
    (h13 : ∀ s, S.map (q.total ((fun i => i.1 * i.2) ⁻¹' s)) ⊤ =
      S.ten.cyl13 X (S.map (p.total s) ⊤)) :
    ∃ (Y : C) (i : Mor Y X), i ≠ 0 ∧ i ⊗ₐ i ≫ₐ p.proj 1 = i ⊗ₐ i

end


public theorem criterion [MeterBridge] {C : Ac.{0}} [Tensor C]
    [Abel C] [Measured C] [TensorMeasured C]
    (S : WireSys C) [S.Complete] [S.Independent] (h : Split S)
    {k : Type} [Field k] [CharZero k] (e : k ≃+* Mor (tUnit C) (tUnit C)) :
    IsAlgClosed k := by
  let : Coeff k C := ⟨e⟩
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  have : IsGalois k p.SplittingField :=
    IsGalois.of_separable_splitting_field hp.separable
  have sur : Function.Surjective (algebraMap k p.SplittingField) := by
    apply trivial_galois (C := C)
    intro X nz r
    exact MeterBridge.diagonal S h nz (pairColors r) (jointColors r)
      (marginal12 r S) (marginal23 r S) (marginal13 r S)
  obtain ⟨a,ha⟩ := (Polynomial.IsSplittingField.splits p.SplittingField p).exists_eval_eq_zero
    (by rw [Polynomial.degree_map]; exact hp.degree_pos.ne')
  obtain ⟨x,rfl⟩ := sur a
  rw [Polynomial.eval_map,Polynomial.eval₂_at_apply] at ha
  exact ⟨x, (algebraMap k p.SplittingField).injective (ha.trans (map_zero _).symm)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin
