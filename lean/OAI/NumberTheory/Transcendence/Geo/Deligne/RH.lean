module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Detect
import OAI.NumberTheory.Transcendence.Geo.Deligne.Excise

/-! # Induction and compactness for rh covers -/
@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deligne

variable {S : Scheme.{0}} {X : SFT S}

section

variable (P : ∀ ⦃Y : SFT S⦄, (Y ⟶ X) → Prop)
variable (map : ∀ ⦃Y Z : SFT S⦄ (f : Y ⟶ X) (g : Z ⟶ Y), P f → P (g ≫ f))

private abbrev packObj {Y : Scheme} (f : Y ⟶ X.X) [IsSFT f] : SFT S :=
  ⟨Y, f ≫ X.π⟩

private def pack {Y : Scheme} (f : Y ⟶ X.X) [IsSFT f] : packObj f ⟶ X :=
  ⟨f, rfl⟩

private def Bad {Y : Scheme} (f : Y ⟶ X.X) : Prop :=
  ∃ _ : IsSFT f, ¬ P (pack f)

include map

private lemma bad_iff {Y : SFT S} (f : Y ⟶ X) :
    Bad P f.hom ↔ ¬ P f := by
  constructor
  · rintro ⟨_, h⟩ pf
    let g : packObj f.hom ⟶ Y := ⟨𝟙 _, (Category.id_comp _).trans f.over.symm⟩
    exact h ((show g ≫ f = pack f.hom from SFT.Hom.ext (Category.id_comp _)) ▸ map f g pf)
  · intro h
    let g : Y ⟶ packObj f.hom := ⟨𝟙 _, (Category.id_comp _).trans f.over⟩
    refine ⟨inferInstance, fun p => h ?_⟩
    rw [← show g ≫ pack f.hom = f from SFT.Hom.ext (Category.id_comp _)]
    exact map _ g p

/-- A sieve covers if it covers on valuation points and is saturated for
two-term covers from proper and open excision. Noetherianity only required
on X itself. -/
theorem rh_induction [RatioBlowup] [AlgebraicGeometry.IsNoetherian X.X]
    (empty : ∀ ⦃Y : SFT S⦄ (f : Y ⟶ X), IsEmpty Y.X → P f)
    (excision : ∀ ⦃Y Z W : SFT S⦄ (f : Y ⟶ X) (i : Z ⟶ Y) (p : W ⟶ Y),
      IsMVExcision i.hom p.hom → P (i ≫ f) → P (p ≫ f) → P f)
    (cover : ∀ {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
      {s : S.pt V} (x : X.pt s),
      ∃ (Y : SFT S) (f : Y ⟶ X) (y : Y.pt s), P f ∧ f.pt y = x) :
    P (𝟙 X) := by
  by_contra h
  let t : Tracker X.X := {
    Bad := Bad P
    start := (bad_iff P map (𝟙 X)).mpr h
    sft _ h := h.choose
    of_comp i f _ b := by
      obtain ⟨_, hn⟩ := b
      let j : packObj (i ≫ f) ⟶ packObj f := ⟨i, (Category.assoc ..).symm⟩
      exact ⟨inferInstance, fun p => hn (map _ j p)⟩
    ne f b := by
      obtain ⟨_, hn⟩ := b
      by_contra! e
      exact hn (empty (pack f) e)
    fork f i p _ _ exc b := by
      obtain ⟨_, hn⟩ := b
      let i' : packObj (i ≫ f) ⟶ packObj f := ⟨i, (Category.assoc ..).symm⟩
      let p' : packObj (p ≫ f) ⟶ packObj f := ⟨p, (Category.assoc ..).symm⟩
      by_cases a : P (pack (i ≫ f))
      · exact .inr ⟨inferInstance, fun b => hn (excision (pack f) i' p' exc a b)⟩
      · exact .inl ⟨inferInstance, a⟩
  }
  obtain ⟨V, r, d, v, x, hx⟩ := t.detected
  obtain ⟨Y, f, y, pf, e⟩ := cover (V := V) ⟨⟨x⟩, rfl⟩
  exact (bad_iff P map f).mp (hx f.hom _ (congrArg (fun w => w.val.hom) e)) pf

end

/-- Every cover on valuation points admits a finite subcover. -/
theorem finite_subcover [RatioBlowup] [AlgebraicGeometry.IsNoetherian X.X]
    {ι : Type*} {Y : ι → SFT S} (f : ∀ i, Y i ⟶ X)
    (h : ∀ {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
      {s : S.pt V} (x : X.pt s), ∃ i, x ∈ Set.range (f i).pt) :
    ∃ t : Finset ι, ∀ {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
      {s : S.pt V} (x : X.pt s), ∃ i ∈ t, x ∈ Set.range (f i).pt := by
  classical
  let P {Z : SFT S} (g : Z ⟶ X) :=
    ∃ t : Finset ι, ∀ {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
      {s : S.pt V} (z : Z.pt s), ∃ i ∈ t, g.pt z ∈ Set.range (f i).pt
  suffices P (𝟙 X) by simpa only [P, SFT.pt_id] using this
  apply rh_induction @P
  · rintro _ _ g k ⟨t, ht⟩
    refine ⟨t, ?_⟩
    intros
    rw [SFT.pt_comp]
    exact ht _
  · intro _ _ e
    refine ⟨∅, ?_⟩
    intro _ _ _ _ _ z
    exact isEmptyElim z.val.support
  · rintro _ _ _ g a b exc ⟨t, ht⟩ ⟨u, hu⟩
    refine ⟨t ∪ u, ?_⟩
    intro V _ _ _ s z
    by_cases hz : z ∈ Set.range a.pt
    · obtain ⟨w, rfl⟩ := hz
      obtain ⟨i, hi, he⟩ := ht w
      exact ⟨i, Finset.mem_union_left _ hi, by simpa using he⟩
    · obtain ⟨w, rfl⟩ := (SFT.existsUnique_pt_of_val exc z hz).exists
      obtain ⟨i, hi, he⟩ := hu w
      exact ⟨i, Finset.mem_union_right _ hi, by simpa using he⟩
  · intro V _ _ _ s x
    obtain ⟨i, y, rfl⟩ := h x
    refine ⟨_, f i, y, ⟨{i}, ?_⟩, rfl⟩
    intro _ _ _ _ _ z
    exact ⟨i, Finset.mem_singleton_self _, z, rfl⟩

end OAI.NumberTheory.Transcendence.Deligne
