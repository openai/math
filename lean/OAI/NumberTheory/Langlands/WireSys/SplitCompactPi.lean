module

public import OAI.NumberTheory.Langlands.WireSys.Compact
public import OAI.NumberTheory.Langlands.CocycleMap
import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-!
# Assembling splittings on Lie targets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open MeasureTheory.Langlands

open scoped Ac


variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

attribute [local instance 90] polishSpace_of_lc

variable [S.Complete] [S.Independent]
variable {p : S.Label (X ⊗ₒ X) G} (hX : 0 < S.mass X)
include hX

/-- Compact splitting reduced to Lie targets, given a countable separating
family of Lie quotients. -/
theorem canSplit_of_pi
    (h : ∀ (L : Type) [Group L] [TopologicalSpace L] [IsCompactLie L]
      [MeasurableSpace L] [BorelSpace L] (f : G →ₜ* L),
      S.CanSplit X (p.map f f.continuous.measurable))
    {I : Type} [Countable I] {H : I → Type}
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsCompactLie (H i)]
    [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    (f : ∀ i, G →ₜ* H i)
    (inj : ∀ x y : G, (∀ i, f i x = f i y) → x = y) :
    S.CanSplit X p := by
  choose u hu using fun i => h _ (f i)

  -- Any two splittings commute, by choosing a splitting on their product target.
  have hc (i j) : (u i).Commute (u j) := by
    let F : G →ₜ* H i × H j := (f i).prod (f j)
    obtain ⟨v,hv⟩ := h _ F
    have a := hv.map (MonoidHom.fst _ _) measurable_fst
    have b := hv.map (MonoidHom.snd _ _) measurable_snd
    erw [Meter.map_map] at a b
    obtain ⟨x,hx⟩ := a.exists_shift (hu i) hX
    obtain ⟨y,hy⟩ := b.exists_shift (hu j) hX
    rw [← hx, ← hy]
    exact ((((v.commute_self.map_left _ _).map_left _ _).map_right _ _).map_right _ _)
  -- Joint label splits through the product, hence already through G.
  obtain ⟨w,hw⟩ := Meter.exists_pi u hc
  let g : G →ₜ* ∀ i, H i :=
    { toFun := fun x i => f i x
      map_one' := funext fun i => map_one _
      map_mul' x y := funext fun i => map_mul ..
      continuous_toFun := continuous_pi fun i => (f i).continuous }
  have emb := (g.continuous.isClosedEmbedding (fun _ _ he => inj _ _ (congrFun he))).measurableEmbedding
  refine (canSplit_map_iff hX g emb).mp ⟨w,Meter.ext_pi ?_⟩
  intro i
  rw [Meter.marginal, Meter.map_map]
  refine (hu i).trans ?_
  rw [← hw]
  exact (w.map_edge (Pi.evalMonoidHom H i) (measurable_pi_apply i)).symm

end OAI.NumberTheory.Langlands.WireSys
