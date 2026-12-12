module

public import OAI.NumberTheory.Vojta.Geometry.OpenHeight.ClosedPoints
public import OAI.NumberTheory.Vojta.Geometry.Birational.Morphism
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Vojta.Geometry.NoetherianInduction
import OAI.NumberTheory.Vojta.Geometry.Counting.ContactIndicator

/-!
# Noetherian descent for the bound of Theorem B
-/

public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace OAI.NumberTheory.Vojta.Geometry.OpenHeight

variable {X Y V : Scheme.{0}}

/-- All points over an appropriate open of Y lift through f without changing their
field (and minimality of field of definition is automatic). -/
theorem lifts
    (i : Y ⟶ X) [IsClosedImmersion i] {f : V ⟶ Y} (hf : Birat f)
    {Z : Set V} (hz : IsClosed Z) (hn : Z ≠ Set.univ) :
    ∃ T : Set Y, IsClosed T ∧ T ≠ Set.univ ∧ ∀ y ∉ T,
      ∀ {F : Type} [Field F] (x : X.pt F) [Mono x.hom],
        x.support = i y → ∃ v : V.pt F, (f ≫ i).pt v = x ∧ v.support ∉ Z ∧ Mono v.hom := by
  obtain ⟨U, j, _, _, _, _⟩ := hf
  have ho : IsOpen (j ⁻¹' Zᶜ) := hz.isOpen_compl.preimage j.continuous
  refine ⟨_, ((j ≫ f).isOpenEmbedding.isOpenMap _ ho).isClosed_compl, ?_, ?_⟩
  · rw [← Set.nonempty_compl, compl_compl]
    apply Set.Nonempty.image
    exact j.denseRange.exists_mem_open hz.isOpen_compl (Set.nonempty_compl.mpr hn)
  intro y hy F _ x _ hx
  obtain ⟨u, hu, rfl⟩ := Set.notMem_compl_iff.mp hy
  obtain ⟨p, rfl⟩ : x ∈ Set.range i.pt := by
    obtain ⟨q, e⟩ := IsClosedImmersion.exists_lift_of_reduced x.hom i (by
      rintro _ ⟨w, rfl⟩
      rw [Subsingleton.elim w (IsLocalRing.closedPoint F)]
      exact ⟨_, hx.symm⟩)
    exact ⟨⟨q⟩, Scheme.pt.ext e⟩
  rw [Scheme.pt.support_pt] at hx
  replace hx := i.isClosedEmbedding.injective hx
  obtain ⟨p, rfl⟩ := (Scheme.pt.mem_range_pt_iff (j ≫ f) p).mpr ⟨u, hx.symm⟩
  have e : (f ≫ i).pt (j.pt p) = i.pt ((j ≫ f).pt p) := by
    rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp]
  refine ⟨_, e, ?_, ?_⟩
  · rw [Scheme.pt.support_pt] at hx
    rw [Scheme.pt.support_pt, (j ≫ f).isOpenEmbedding.injective hx]
    exact hu
  · have : Mono ((j.pt p).hom ≫ f ≫ i) := by
      change Mono ((f ≫ i).pt (j.pt p)).hom
      rw [e]
      infer_instance
    exact mono_of_mono _ (f ≫ i)

/-- Globalize the bound from (birational models of) subvarieties meeting the
geometric open. The input asks a bound for v even when the field of definition drops
under the birational model; in fact we apply the input only when it does not drop. -/
theorem globalize_bound [NoetherianSpace X]
    {K : Type} [Field K] [NumberField K] {π : X ⟶ Sp K}
    {D : Set X} {M : ReductionModel π} {hH : X → ℝ} {c : ℝ} {r : ℕ}
    (hd : ∀ {Y : Scheme.{0}} [IsIntegral Y] [Nontrivial Y]
      (i : Y ⟶ X) [IsClosedImmersion i], i ⁻¹' exceptional π D ≠ Set.univ →
      ∃ (V : Scheme.{0}) (f : V ⟶ Y), Birat f ∧
        ∃ Z : Set V, IsClosed Z ∧ Z ≠ Set.univ ∧
          ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (v : V.pt F) [Mono v.hom],
            v.support ∉ Z → Module.finrank ℚ F ≤ r * Module.finrank ℚ K →
              c * hH ((f ≫ i) v.support) ≤ logDiscr F + M.count D ((f ≫ i).pt v) + C) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F) [Mono x.hom],
      x.support ∉ exceptional π D → Module.finrank ℚ F ≤ r * Module.finrank ℚ K →
        c * hH x.support ≤ logDiscr F + M.count D x + C := by
  let P (s : X) (C : ℝ) : Prop :=
    ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F) [Mono x.hom],
      x.support = s → Module.finrank ℚ F ≤ r * Module.finrank ℚ K →
        c * hH s ≤ logDiscr F + M.count D x + C
  refine (globalize (exceptional π D) P ?_ ?_).elim (by
    rintro _ ⟨_, he, C, h⟩
    refine ⟨C, ?_⟩
    intro F _ _ x _ hx
    exact h _ (fun e => hx (he e)) x rfl)
  · intro s _ _ h p F _ _ x _ hx hF
    exact (p x hx hF).trans (by gcongr)
  · intro Y _ i _ hi
    cases subsingleton_or_nontrivial Y
    · let y := genericPoint Y
      refine ⟨∅, isClosed_empty, Set.empty_ne_univ, c * hH (i y), ?_⟩
      intro y' _ F _ _ x _ _ _
      rw [Subsingleton.elim y' y]
      exact le_add_of_nonneg_left (add_nonneg logDiscr_nonneg (M.count_nonneg _ _))
    obtain ⟨V, f, hf, Z, hz, hn, C, hC⟩ := hd i hi
    obtain ⟨T, hT, hne, L⟩ := lifts i hf hz hn
    refine ⟨T, hT, hne, C, ?_⟩
    intro y hy F _ _ x _ hx hF
    obtain ⟨v, rfl, hv, _⟩ := L y hy x hx
    rw [← hx, Scheme.pt.support_pt]
    exact hC v hv hF

end OAI.NumberTheory.Vojta.Geometry.OpenHeight
