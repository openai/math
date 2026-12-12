module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Extraction
import OAI.NumberTheory.Transcendence.Geo.Resolution.Disjoint
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import OAI.NumberTheory.Transcendence.Geo.Proj.ProjectiveClopen

/-!
# Vertical models: assembling the connected components
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

open Limits

variable {ι : Type} [Finite ι]

attribute [local instance] sigma_open sigma_closed

namespace Vertical

lemma of_iso {U' : Scheme.{0}} (e : U' ⟶ U) [IsIso e] (h : Vertical f V (e ≫ g)) :
    Vertical f V g := by
  obtain ⟨X,T,hT⟩ := h
  have range : Set.range (inv e ≫ T.j) = Set.range T.j := by
    change Set.range (T.j ∘ inv e) = _
    rw [Set.range_comp, (inv e).surjective.range_eq, Set.image_univ]
  let R : Journey f V g X := {
    T with
    j := inv e ≫ T.j
    op := inferInstance
    comm := by rw [Category.assoc, T.comm, IsIso.inv_hom_id_assoc]
    interior := range.trans T.interior
    ample := by rw [range]; exact T.ample }
  exact ⟨X,R,fun x => (hT x).trans (Set.ext_iff.mp range.symm x)⟩

private lemma of_coproduct (Z : ι → Scene k)
    (π : (∐ fun i => (Z i).X) ⟶ Sp k) [Smooth π]
    (base : ∀ i, Sigma.ι _ i ≫ π = (Z i).π)
    (p : (∐ fun i => (Z i).X) ⟶ B) [IsProjective p] (over : p ≫ f = π)
    (j : U ⟶ ∐ fun i => (Z i).X) [IsOpenImmersion j] (comm : j ≫ p = g)
    (interior : Set.range j = p ⁻¹' V)
    (ample : AmpleUnit V → AmpleUnit (Set.range j))
    (bare : ∀ i x, ((Z i).border x).Bare ↔ Sigma.ι (fun i => (Z i).X) i x ∈ Set.range j) :
    Vertical f V g := by
  let Y := fun i => (Z i).X
  have comp : CompactSpace (∐ Y :) := by
    have c (i) : CompactSpace (Y i) := (Z i).compact
    exact (sigmaMk Y).compactSpace
  obtain ⟨n,hn⟩ := (Set.finite_range fun i => (Z i).n).bddAbove
  choose w e using fun l => sigma_ideal (X := Y) fun i => (Z i).wall l
  have top (l i x) : (w l).stalk (Sigma.ι Y i x) = ⊤ ↔
      ((Z i).wall l).stalk x = ⊤ := by
    rw [← e, stalk_comap, map_top_iff]
  have past (y) (l) (hl : n ≤ l) : (w l).stalk y = ⊤ := by
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    exact (top l i x).mpr ((Z i).past x l ((hn (Set.mem_range_self i)).trans hl))
  have clean (y) (T : Finset ℕ) :
      CleanAt (π.smoothAt y) (T.sup fun l => (w l).stalk y) T.card := by
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    apply clean_of_open (base i) (hy := (Z i).π.smoothAt x)
    dsimp only [Y] at e ⊢
    simp_rw [Finset.sup_eq_iSup, Ideal.map_iSup, ← stalk_comap, e, ← Finset.sup_eq_iSup]
    exact (Z i).cleanAt x T
  let X : Scene k := {
    X := ∐ Y, π := π, n := n, wall := w, past := past, clean := clean }
  let R : Journey f V g X := {
    p := p, proj := inferInstanceAs (IsProjective p), over := over, j := j
    op := inferInstanceAs (IsOpenImmersion j)
    comm := comm, interior := interior, ample := ample }
  refine ⟨_,R,fun y => ?_⟩
  rw [Scene.free_empty]
  change (∀ l, (w l).stalk y = ⊤) ↔ y ∈ Set.range j
  obtain ⟨i,x,rfl⟩ := sigma_cover (X := Y) y
  exact (forall_congr' (fun l => top l i x)).trans (bare i x)

lemma sigma {W : ι → Scheme.{0}} {g : (∐ W) ⟶ B}
    (h : ∀ i, Vertical f V (Sigma.ι W i ≫ g)) :
    Vertical f V g := by
  choose Z R hR using h
  let Y := fun i => (Z i).X
  let p : (∐ Y) ⟶ B := Sigma.desc (fun i => (R i).p)
  let π : (∐ Y) ⟶ Sp k := Sigma.desc (fun i => (Z i).π)
  let j := Sigma.desc (fun i => (R i).j ≫ Sigma.ι Y i)
  have base (i) : Sigma.ι Y i ≫ π = (Z i).π := Sigma.ι_comp_desc ..
  have po (i) : Sigma.ι Y i ≫ p = (R i).p := Sigma.ι_comp_desc ..
  have jo (i) : Sigma.ι W i ≫ j = (R i).j ≫ Sigma.ι Y i := Sigma.ι_comp_desc ..
  have localSmooth : IsZariskiLocalAtSource (@Smooth : MorphismProperty Scheme.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)
  have : Smooth π := IsZariskiLocalAtSource.sigmaDesc (P := @Smooth)
    (fun i => (Z i).smooth)
  have : IsProjective p :=
    (IsProjective.iff_clopen_cover p _ sigma_cover).mpr fun i => by
      rw [po]; exact (R i).proj
  have : IsOpenImmersion j := by
    apply isOpenImmersion_sigmaDesc
    intro i l ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    exact ne (congrArg Sigma.fst ((sigmaι_eq_iff Y i l _ _).mp e.symm))
  have over : p ≫ f = π :=
    Sigma.hom_ext _ _ fun i => by rw [← Category.assoc, po, base, (R i).over]
  have comm : j ≫ p = g :=
    Sigma.hom_ext _ _ fun i => by
      rw [← Category.assoc, jo, Category.assoc, po, (R i).comm]
  have range (i x) : Sigma.ι Y i x ∈ Set.range j ↔ x ∈ Set.range (R i).j := by
    constructor
    · rintro ⟨u,e⟩
      obtain ⟨l,v,rfl⟩ := sigma_cover u
      rw [← Hom.comp_apply, jo, Hom.comp_apply] at e
      cases (sigmaι_eq_iff ..).mp e
      exact Set.mem_range_self _
    · rintro ⟨u,rfl⟩
      rw [← Hom.comp_apply, ← jo, Hom.comp_apply]
      exact Set.mem_range_self _
  refine of_coproduct Z π base p over j comm ?_ ?_ ?_
  · apply Set.ext
    intro y
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    change _ ↔ p (Sigma.ι Y i x) ∈ V
    rw [range, (R i).interior, ← Hom.comp_apply, po]
    rfl
  · intro hv
    refine sigma_ample (X := Y) fun i => ?_
    rw [show (Sigma.ι Y i) ⁻¹' Set.range j = _ from Set.ext (range i)]
    exact (R i).ample hv
  · exact fun i x => ((R i).bare_iff (hR i) x).trans (range i x).symm

end Vertical

lemma vertical {W : Scheme.{0}}
    (f : B ⟶ Sp k) [IsQuasiProjective f] [Smooth f]
    (a : W ⟶ B) [IsOpenImmersion a]
    (i : U ⟶ W) [IsClosedImmersion i] [Smooth (i ≫ a ≫ f)] :
    Vertical f (Set.range a) (i ≫ a) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : QuasiCompact f := IsQuasiProjective.quasiCompact
  let u := i ≫ a ≫ f
  have := LocallyOfFiniteType.isLocallyNoetherian u
  have := QuasiCompact.compactSpace_of_compactSpace u
  have : AlgebraicGeometry.IsNoetherian U := {}
  have := AlgebraicGeometry.IsNoetherian.noetherianSpace (X := U)
  let I := irreducibleComponents U
  have : Finite I := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have cl (c : I) := u.isClopen_component_of_smooth c.property
  let O (c : I) : U.Opens := ⟨_,(cl c).isOpen⟩
  let Z (c : I) : Scheme := O c
  let e : (∐ Z) ⟶ U := Sigma.desc (fun c => (O c).ι)
  have : IsIso e := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    constructor
    · apply isOpenImmersion_sigmaDesc
      intro c d ne
      apply Set.disjoint_left.mpr
      intro x (hx : x ∈ Set.range (O c).ι) (hd : x ∈ Set.range (O d).ι)
      rw [Opens.range_ι] at hx hd
      exact ne (Subtype.ext
        ((Scheme.connectedComponent_eq u.isDomain_os c.property hx).symm.trans
          (Scheme.connectedComponent_eq u.isDomain_os d.property hd)))
    · refine ⟨fun x => ?_⟩
      let c : I := ⟨_,irreducibleComponent_mem_irreducibleComponents x⟩
      let y : Z c := (⟨x,mem_irreducibleComponent⟩ : O c)
      refine ⟨Sigma.ι Z c y, (Hom.comp_apply (Sigma.ι Z c) e y).symm.trans ?_⟩
      exact congrArg (fun f : Z c ⟶ U => f y) (Sigma.ι_comp_desc _ _)
  apply Vertical.of_iso e
  apply Vertical.sigma
  intro c
  have : IsClosedImmersion (O c).ι := by
    apply IsClosedImmersion.of_isPreimmersion
    rw [Opens.range_ι]
    exact (cl c).isClosed
  have : Smooth (((O c).ι ≫ i) ≫ a ≫ f) := by
    rw [Category.assoc]; infer_instance
  have : ConnectedSpace (Z c) :=
    isConnected_iff_connectedSpace.mp c.property.1.isConnected
  rw [← Category.assoc, show Sigma.ι Z c ≫ e = _ from Sigma.ι_comp_desc .., ← Category.assoc]
  exact vertical_connected f a ((O c).ι ≫ i)

end OAI.NumberTheory.Transcendence.Resolution
