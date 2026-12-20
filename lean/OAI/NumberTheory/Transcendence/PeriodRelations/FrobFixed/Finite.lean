module
public import OAI.NumberTheory.Transcendence.PeriodRelations.FrobFixed.Points

/-!
# Finiteness of Frobenius-fixed points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FrobFixed

open EffectivePlaces CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {F k : Type} [Field F] [Field k] {p n : ℕ} [Fact p.Prime]
variable {X : SchFT k} {f : X ⟶ X}

open TopologicalSpace

lemma finite (hf : IsFrob p n f) (hn : 0 < n) : Finite (Fixed f) := by
  let i := equalizer.ι f.hom (𝟙 _)
  let Z := equalizer f.hom (𝟙 _)
  have := etale hf hn
  let lift (x : Fixed f) : Sp k ⟶ Z :=
    equalizer.lift x.val (x.prop.2.trans (Category.comp_id _).symm)
  have eq (x) : lift x ≫ i = x.val := equalizer.lift_ι ..
  have et (x) : Etale (lift x) := by
    have : Etale (lift x ≫ eqMap f) := by
      rw [eqMap, ← Category.assoc, eq x,x.prop.1]
      infer_instance
    exact Etale.of_comp _ (eqMap f)
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (eqMap f)
  have : AlgebraicGeometry.IsNoetherian Z :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian (eqMap f) }

  let U (x : Fixed f) := Set.range (lift x)
  have ou (x) : IsOpen (U x) := (lift x).isOpenMap.isOpen_range
  obtain ⟨s,hs⟩ := (NoetherianSpace.isCompact (⋃ x, U x)).elim_finite_subcover U ou le_rfl
  suffices ∀ x : Fixed f, x ∈ s from Finite.of_surjective (Subtype.val : s → Fixed f)
    (fun x => ⟨⟨x,this x⟩,rfl⟩)
  let pt (x : Fixed f) : X.ratPt :=
    X.sectionEquiv.symm ⟨x.val,x.prop.1⟩
  intro x
  let a := (IsLocalRing.closedPoint k)
  obtain ⟨y,hy,b,e⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_iUnion.mpr ⟨x, a, rfl⟩))
  have eq_pt : pt y = pt x := by
    apply X.support_injective
    change y.val a = x.val a
    erw [← eq y, ← eq x, Scheme.Hom.comp_apply (lift y), Scheme.Hom.comp_apply (lift x),
      show lift y a = lift y b from congrArg _ (Subsingleton.elim ..), e]
  have : y = x := Subtype.ext (congrArg (fun t => t.val.hom) eq_pt)
  exact this ▸ hy

end OAI.NumberTheory.Transcendence.PeriodRelations.FrobFixed
