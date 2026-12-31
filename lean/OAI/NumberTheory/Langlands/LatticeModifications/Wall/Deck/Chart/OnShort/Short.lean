module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallRibbon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BackdropAPI
public import OAI.AlgebraicGeometry.Langlands.CFF.CurveFrames

/-!
# Short-arc quantification

For fixed background and chart we allow enlargement of the pole
set avoiding any one specified good place; then further poles are
arbitrary. For fixed sufficiently small positive precision we test
arcs on curves with sufficiently short legs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart

open AlgebraicGeometry.Langlands
open Filter Topology

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable {Y : Deck O σ} {D : Setting R} {r : Reading D O}
variable {F : FieldOver R.toGround} {C : Scene S F}
variable {L : CFF.FunctionField R.k} {T : Finset L.Places} {b : BG Y.special L T}
         (j : Y.Chart b) (ct : Y.Activation r C)

/-- Test on arcs on curves. -/
def OnShort (P : ∀ {U δ}, j.Arc ct U δ → Prop) : Prop :=
  ∀ w ∉ T, ∃ V, T ⊆ V ∧ w ∉ V ∧
    ∀ U, V ⊆ U → U.Nonempty → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∃ e > 0, ∀ a : j.Arc ct U δ, Berk.IsCurve a.A →
        LegsBound a.Γ U e → P a

namespace OnShort
variable {j ct} {P Q : ∀ {U δ}, j.Arc ct U δ → Prop}

lemma of_forall (h : ∀ {U δ} (a : j.Arc ct U δ), Berk.IsCurve a.A → P a) : j.OnShort ct P :=
  fun _ hw => ⟨_, Finset.Subset.refl T, hw, fun _ _ _ =>
    Eventually.of_forall fun _ => ⟨1,one_pos,fun a ha _ => h a ha⟩⟩

lemma mono (hp : j.OnShort ct P)
    (h : ∀ {U δ} (a : j.Arc ct U δ), P a → Q a) : j.OnShort ct Q := by
  intro w hw
  obtain ⟨V,s,v,g⟩ := hp w hw
  refine ⟨V,s,v,fun U hu ne => (g U hu ne).mono ?_⟩
  rintro _ ⟨e,he,f⟩
  exact ⟨e,he,fun a ha bnd => h a (f a ha bnd)⟩

lemma and (hp : j.OnShort ct P) (hq : j.OnShort ct Q) :
    j.OnShort ct (fun a => P a ∧ Q a) := by
  classical
  intro w hw
  obtain ⟨V,s,v,g⟩ := hp w hw
  obtain ⟨W,_,w',k⟩ := hq w hw
  refine ⟨V ∪ W, s.trans Finset.subset_union_left,by simp [v,w'],?_⟩
  intro U h ne
  obtain ⟨u,u'⟩ := Finset.union_subset_iff.mp h
  refine ((g U u ne).and (k U u' ne)).mono ?_
  rintro _ ⟨⟨e,he,g'⟩,f,hf,k'⟩
  refine ⟨_,lt_min he hf,fun a ha bn =>
    ⟨g' a ha (fun i hi x => le_of_le_min_left (bn i hi x)),
     k' a ha (fun i hi x => le_of_le_min_right (bn i hi x))⟩⟩

lemma mp (hp : j.OnShort ct P) (h : j.OnShort ct fun a => P a → Q a) : j.OnShort ct Q :=
  (hp.and h).mono fun _ ha => ha.2 ha.1

lemma conditions :
    j.OnShort ct fun {U δ} a => U.Nonempty ∧ 0 < δ ∧ Berk.IsCurve a.A :=
  fun _ hw => ⟨_, Finset.Subset.refl T, hw, fun _ _ u =>
    (eventually_mem_nhdsWithin).mono fun _ p => ⟨1,one_pos,fun _ h _ => ⟨u,p,h⟩⟩⟩

end OnShort
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart
