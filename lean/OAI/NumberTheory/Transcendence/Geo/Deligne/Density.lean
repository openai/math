module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Site
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
import OAI.NumberTheory.Transcendence.Geo.Deligne.Excise

/-!
# Valuation points on good pairs

Over a field of characteristic zero, any valuation point of a finite type
separated scheme lifts to a valuation point dominant on the interior of a good
pair. Moreover one can impose finitely many conditions to have morphisms of
pairs. This gives the cofilteredness/density properties in `ValDensity`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

/-- Inputs besides resolution (assembly target). -/
class SnPair.ProjectiveInputs : Prop where
  smooth {K : Type} [Field K] [CharZero K] (X : SchFT K) [Smooth X.π] :
    IsReduced X.X
  prod {K : Type} [Field K] [CharZero K] (X Y : SchFT K)
    [IsProjective X.π] [IsProjective Y.π] : IsProjective (X.prod Y).π
  affine {K : Type} [Field K] [CharZero K] (X : SchFT K) [IsAffine X.X] :
    IsQuasiProjective X.π

variable {K : Type} [Field K]

namespace Resolution.Model

instance {U : Scheme} {u : U ⟶ Sp K} (M : Model u) : IsSFT M.π where
  toIsSeparated := IsQuasiProjective.isSeparated _
  toLocallyOfFiniteType := IsQuasiProjective.locallyOfFiniteType _
  toQuasiCompact := IsQuasiProjective.quasiCompact

/-- Projective resolution model as a good pair (keeping a chosen interior). -/
abbrev snPair {U : SchFT K} {u : U.X ⟶ Sp K}
    (M : Model u) [IsProjective M.π] (e : u = U.π) : SNC K where
  bar := ⟨M.Y, M.π⟩
  Label := Fin M.n
  D := M.V
  snc := M.snc
  projective := ‹IsProjective M.π›
  U := U
  j := ⟨M.j, M.over.trans e⟩
  openImm := M.openImm
  range := M.range

end Resolution.Model

namespace SnPair

variable [CharZero K] [Resolution]

lemma compactify (U : SchFT K) [IsQuasiProjective U.π] [Smooth U.π] :
    ∃ X : SNC K, X.U = U ∧ IsDominant X.j.hom := by
  obtain ⟨M, _⟩ := Resolution.compactify U.π inferInstance
  exact ⟨M.snPair (U := U) rfl, rfl, ⟨M.dense⟩⟩

lemma compactify_affine (U : SchFT K) [IsAffine U.X] [Smooth U.π] :
    ∃ X : SNC K, X.U = U ∧ IsDominant X.j.hom := by
  obtain ⟨M, _, -⟩ := Resolution.compactifyAffine U.π inferInstance
  exact ⟨M.snPair (U := U) rfl, rfl, ⟨M.dense⟩⟩

lemma refine_pair [ProjectiveInputs] {X Y : SNC K} (f : X.U ⟶ Y.U) :
    ∃ (W : SNC K) (a : W ⟶ X) (b : W ⟶ Y),
      IsIso a.U ∧ b.U = a.U ≫ f ∧ IsDominant W.j.hom := by
  let P := X.bar.prod Y.bar
  have : IsProjective P.π := ProjectiveInputs.prod ..
  have := IsProjective.isQuasiProjective P.π
  let g := SFT.pair X.j (f ≫ Y.j)
  have : IsImmersion (g.hom ≫ (SFT.fst _ _).hom) := by
    rw [SFT.pair_fst_hom]
    infer_instance
  have : IsImmersion g.hom := IsImmersion.of_comp g.hom (SFT.fst _ _).hom
  obtain ⟨M, p, r⟩ := Resolution.resolve g.hom P.π (g.over.symm ▸ inferInstanceAs (Smooth X.U.π))
  have := r.projective_comp inferInstance
  let W := M.snPair (U := X.U) g.over
  let p' : W.bar ⟶ P := ⟨p, r.over⟩
  have e : W.j ≫ p' = g := SFT.Hom.ext r.comm
  exact ⟨W,
    ⟨p' ≫ SFT.fst _ _, 𝟙 X.U, by rw [← Category.assoc, e, SFT.pair_fst, Category.id_comp]⟩,
    ⟨p' ≫ SFT.snd _ _, f, by rw [← Category.assoc, e, SFT.pair_snd]⟩,
    (inferInstance : IsIso (𝟙 X.U)), (Category.id_comp f).symm, ⟨M.dense⟩⟩

end SnPair

namespace Deligne

lemma dominant_sp_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (h : Function.Injective f) : IsDominant (Sp.map f) := by
  constructor
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mpr
  have e : RingHom.ker f = ⊥ := (RingHom.ker_eq_bot_iff_eq_zero f).mpr fun _ hx =>
    h (hx.trans (map_zero f).symm)
  rw [e]; exact bot_le

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]

private lemma dominates_affine {X : SchFT K} (x : X.X.pt V) :
    ∃ (Y : SchFT K) (y : Y.X.pt V) (g : Y ⟶ X),
      g.hom.pt y = x ∧ IsAffine Y.X ∧ AlgebraicGeometry.IsReduced Y.X ∧ IsDominant y.hom := by
  obtain ⟨R, _, i, z, hz, hi⟩ :
      ∃ (R : Type) (_ : CommRing R) (i : Sp R ⟶ X.X) (z : (Sp R).pt V),
        i.pt z = x ∧ IsOpenImmersion i := by
    obtain ⟨a, z, hz⟩ := Scheme.OpenCover.exists_pt X.X.affineCover x
    exact ⟨_, _, X.X.affineCover.f a, z, hz, (inferInstance : IsOpenImmersion (X.X.affineCover.f a))⟩
  have : IsLocallyNoetherian X.X := LocallyOfFiniteType.isLocallyNoetherian X.π
  have : IsSFT i := {}
  let f := z.toRingHom
  let q := Sp.map f.rangeRestrict
  have : IsClosedImmersion q := .spec_of_surjective _ f.rangeRestrict_surjective
  have : IsSFT q := {}
  let p := f.range.subtype
  refine ⟨⟨_, (q ≫ i) ≫ X.π⟩, Sp.pt p, ⟨q ≫ i, rfl⟩, ?_,
    inferInstanceAs (IsAffine (Sp f.range)),
    inferInstanceAs (AlgebraicGeometry.IsReduced (Sp f.range)),
    dominant_sp_map p Subtype.val_injective⟩
  change (q ≫ i).pt (Sp.pt p) = x
  rw [Scheme.pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt, show p.comp f.rangeRestrict = f by rfl]
  simpa [f]

variable [CharZero K] [Resolution] [SnPair.ProjectiveInputs]

private lemma lift_dominant_model (X : SchFT K) [IsAffine X.X]
    [AlgebraicGeometry.IsReduced X.X] (x : X.X.pt V) [IsDominant x.hom] :
    ∃ (W : SNC K) (z : W.U.X.pt V) (f : W.U ⟶ X),
      f.hom.pt z = x ∧ IsDominant z.hom := by
  let a := algebraMap V (FractionRing V)
  have : IsDominant (Sp.map a) := dominant_sp_map _ (IsFractionRing.injective _ _)
  let y := x.map a
  have : IsDominant y.hom := inferInstanceAs (IsDominant (Sp.map a ≫ x.hom))
  -- resolve the smooth locus
  have : Nonempty X.X := ⟨x.support⟩
  let U := X.π.smoothLocus
  obtain ⟨v, hv⟩ := y.hom.denseRange.exists_mem_open U.isOpen
    X.π.dense_smoothLocus_of_perfectField.nonempty
  obtain ⟨t, ht⟩ : y ∈ Set.range U.ι.pt := by
    rw [Scheme.pt.mem_range_pt_iff, U.range_ι]
    exact (Subsingleton.elim v (IsLocalRing.closedPoint _) ▸ hv :
      y.hom (IsLocalRing.closedPoint _) ∈ (U : Set X.X))
  have : IsDominant (t.hom ≫ U.ι) := by
    change IsDominant (U.ι.pt t).hom
    rw [ht]
    infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion t.hom U.ι
  have := SnPair.ProjectiveInputs.affine X
  obtain ⟨M, p, r⟩ := Resolution.resolve U.ι X.π (by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique (fun s _ => s.property))
  have := r.projective
  have := IsProjective.isProper p
  obtain ⟨z, hz, he⟩ := (p.existsUnique_val x (M.j.pt t) (by
    rw [← Scheme.pt.pt_comp, r.comm, ht])).exists
  have : IsDominant M.j := ⟨M.dense⟩
  have : IsDominant (Sp.map a ≫ z.hom) := by
    change IsDominant (z.map a).hom
    rw [he]
    exact (inferInstance : IsDominant (t.hom ≫ M.j))
  let Y : SchFT K := ⟨M.Y, M.π⟩
  have : Smooth Y.π := inferInstanceAs (Smooth M.π)
  have : IsQuasiProjective Y.π := M.quasiProjective
  obtain ⟨W, hW, -⟩ := SnPair.compactify Y
  refine ⟨W, ?_⟩
  rw [hW]
  exact ⟨z, ⟨p, r.over⟩, hz, IsDominant.of_comp (Sp.map a) z.hom⟩

variable {s : (Sp K).pt V}

lemma lift_dominant (X : SchFT K) (x : X.pt s) :
    ∃ (W : SNC K) (z : W.U.pt s) (f : W.U ⟶ X),
      f.pt z = x ∧ IsDominant z.val.hom := by
  obtain ⟨Y, y, g, hy, _, _, _⟩ := dominates_affine x.val
  obtain ⟨W, z, f, hz, d⟩ := lift_dominant_model Y y
  refine ⟨W, ⟨z, ?_⟩, f ≫ g, Subtype.ext ?_, d⟩
  · rw [← f.pt_over, hz, ← g.pt_over, hy, x.property]
  · change (f.hom ≫ g.hom).pt z = _
    rw [Scheme.pt.pt_comp, hz, hy]

omit [IsDomain V] [ValuationRing V] in
lemma refine_pt {W X : SNC K} (z : W.U.pt s) (hd : IsDominant z.val.hom)
    (f : W.U ⟶ X.U) :
    ∃ (W' : SNC K) (t : W'.U.pt s) (a : W' ⟶ W) (b : W' ⟶ X),
      a.U.pt t = z ∧ b.U.pt t = f.pt z ∧
      IsDominant t.val.hom ∧ IsDominant W'.j.hom := by
  obtain ⟨W', a, b, _, h, d⟩ := SnPair.refine_pair f
  refine ⟨W', (inv a.U).pt z, a, b, ?_, ?_, ?_, d⟩
  · rw [← SFT.pt_comp, IsIso.inv_hom_id, SFT.pt_id]
  · rw [h, ← SFT.pt_comp, IsIso.inv_hom_id_assoc]
  · exact (inferInstance : IsDominant (z.val.hom ≫ (inv a.U).hom))

lemma lift_dominant_pair {X : SNC K} (x : X.U.pt s) :
    ∃ (W : SNC K) (z : W.U.pt s) (a : W ⟶ X),
      a.U.pt z = x ∧ IsDominant z.val.hom ∧ IsDominant W.j.hom := by
  obtain ⟨W, z, f, rfl, d⟩ := lift_dominant _ x
  obtain ⟨W', t, _, b, _, h⟩ := refine_pt z d f
  exact ⟨W', t, b, h⟩

omit [Resolution] [CharZero K] [SnPair.ProjectiveInputs]
    [IsDomain V] [ValuationRing V] in
lemma dominant_ext {X Y : SchFT K} [AlgebraicGeometry.IsReduced X.X]
    (x : X.pt s) (hx : IsDominant x.val.hom)
    {f g : X ⟶ Y} (e : f.pt x = g.pt x) : f = g :=
  SFT.Hom.ext <| ext_of_isDominant_of_isSeparated Y.π
    (f.over.trans g.over.symm) x.val.hom (congrArg (fun w => w.val.hom) e)

theorem ValDensity.assemblyStep : ValDensity where
  all s := {
    exists_lift Y x := by
      obtain ⟨W, z, f, e, -⟩ := lift_dominant Y x
      exact ⟨W, z, f, e⟩
    pair {X Y} x y := by
      obtain ⟨W, z, p, e, d⟩ := lift_dominant _ (SFT.pairPt x y)
      obtain ⟨W₁, t, a, f, ht, hx, dt, -⟩ := refine_pt z d (p ≫ SFT.fst _ _)
      obtain ⟨W₂, v, b, g, hv, hy, -⟩ := refine_pt t dt (a.U ≫ p ≫ SFT.snd _ _)
      exact ⟨W₂, v, b ≫ f, g, by simp [hv, hx, e], by simp [hy, ht, e]⟩
    equalize {X Y} f g x h := by
      obtain ⟨W, z, a, rfl, _, _⟩ := lift_dominant_pair x
      have := SnPair.ProjectiveInputs.smooth W.bar
      refine ⟨W, z, a, rfl, SnPair.Hom.ext ?_⟩
      apply dominant_ext (W.j.pt z) (inferInstance : IsDominant (z.val.hom ≫ W.j.hom))
      rw [← SFT.pt_comp, ← SFT.pt_comp, ← (a ≫ f).comm, ← (a ≫ g).comm]
      simp [h]
    equalizeU f g x h := by
      obtain ⟨W, z, a, rfl, d, -⟩ := lift_dominant_pair x
      have := SnPair.ProjectiveInputs.smooth W.U
      exact ⟨W, z, a, rfl, dominant_ext z d (by simpa)⟩
  }

end Deligne
end OAI.NumberTheory.Transcendence
