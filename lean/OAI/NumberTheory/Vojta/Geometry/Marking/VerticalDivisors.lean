module

import OAI.NumberTheory.Vojta.Geometry.LineBundle.BaseChange
import OAI.NumberTheory.Vojta.Geometry.Marking.Bertini
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalComparison
import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus
import OAI.NumberTheory.Vojta.Geometry.Marking.ProjectiveModels
public import OAI.NumberTheory.Vojta.Geometry.Exceptional.Properties
public import OAI.NumberTheory.Vojta.Geometry.Marking.TotalSpace

/-!
# Marking the total space

The step “Marking the total space” in Theorem C. Interface: `TotalSpaceMarking`.
Here we deduce it from `ExceptionalLocusTheorem` (used only for bigness iff LGT)
and compatibility of canonical lines.

* `marking`: take the closure, as in the manuscript, via
  `geom_model` (we use schematic density to get geometric integrality).
  Resolve and restrict to the generic fibre. It is still a resolution:
  the SNC check is `generic_sncAt` (generic smoothness over a characteristic
  zero field with SNC labels); the log canonical restriction is `generic_log`.
  Thus the log canonical bundle restricts big.
* `vertical`: the needed part of “Adding a vertical divisor”. Twisting by
  some pullback makes the bundle big (`vertical_big`); a general section
  cuts a simple marking (`exists_mark`). We don't need to control the marking
  divisor itself on the base, only its pullback to the resolution.
  The mechanism in `vertical_big` follows the manuscript: exhibit an ample
  plus effective decomposition by producing, up to vertical twist, a
  nonvanishing (somewhere) section, based on such a section on the generic
  fibre. We use flat base change over a suitable affine and clear poles by
  twisting.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle Filter

namespace OAI.NumberTheory.Vojta.Geometry.Mark

variable {X Y S : Scheme.{0}} {K : Type} [Field K]

lemma extend_eff [CompactSpace X] [QuasiSeparatedSpace X]
    {L M : X.Line} {s : X.Raw} (hs : M.Reg s)
    (j : Y ⟶ X) [IsOpenImmersion j] (hr : Set.range j = X.unitOpen s)
    (h : Eff (j.lineMap L)) :
    ∀ᶠ n : ℕ in atTop, Eff (M^n * L) := by
  obtain ⟨_, ht', y, hy⟩ := h
  obtain ⟨t, ht, rfl⟩ := exists_of_reg_pull j ht'
  rw [hr] at ht
  have hx : j y ∈ X.unitOpen s := hr.le (Set.mem_range_self _)
  filter_upwards [hs.eventually_extend ht] with n hn
  obtain ⟨w, hw, e, -⟩ := hn
  refine ⟨w, hw, j y, ?_⟩
  rw [e _ hx]
  exact ((hs.mem_unitOpen.mp hx).pow _).mul ((isUnit_map_iff (j.mapOs y) _).mp hy)

section vertical

variable {i : Sp K ⟶ S} [Flat i] {f : X ⟶ S} [IsProjective f]
    {j : Y ⟶ X} {p : Y ⟶ Sp K}

lemma eff_restrict
    (sq : IsPullback j p f i) {L : X.Line}
    (h : Eff (j.lineMap L))
    {R : CommRingCat} (a : Spec R ⟶ S) [IsOpenImmersion a]
    (ha : Set.range i ⊆ Set.range a) :
    Eff ((pullback.fst f a).lineMap L) := by
  obtain ⟨σ, he⟩ := Spec.map_surjective (IsOpenImmersion.lift a i ha)
  have ha : Spec.map σ ≫ a = i := he ▸ IsOpenImmersion.lift_fac _ _ ha
  have hf : Flat (Spec.map σ) :=
    Flat.isStableUnderBaseChange.hasOfPostcompProperty_monomorphisms.of_postcomp
      (Spec.map σ) a (inferInstanceAs (Mono a)) (ha.symm ▸ inferInstanceAs (Flat i))
  let b : Y ⟶ pullback f a := pullback.lift j (p ≫ Spec.map σ) (by rw [sq.w, Category.assoc, ha])
  have hb : b ≫ pullback.fst f a = j := pullback.lift_fst ..
  obtain ⟨_, hA⟩ := IsProjective.exists_isAmple (pullback.snd f a)
  have := hA.compactSpace
  have := hA.isSeparated
  apply Eff.of_flat (p := p) (b := b) (p₀ := pullback.snd f a) _ _ (Flat.SpecMap_iff.mp hf)
  · rwa [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, hb]
  · change IsPullback b p (pullback.snd f a) (Spec.map σ)
    exact .of_right (by rw [ha, hb]; exact sq) (pullback.lift_snd ..) (.of_hasPullback f a)

lemma vertical_big [IrreducibleSpace X] [IrreducibleSpace Y]
    {A : X.Line} (hA : A.IsAmple) (sq : IsPullback j p f i)
    {L : X.Line} (h : Big (j.lineMap L))
    {M : S.Line} (hM : M.IsAmple) :
    ∃ q : ℕ, (M ^ q).GloballyGenerated ∧ Big (L * f.lineMap (M ^ q)) := by
  have := hA.compactSpace
  have := hA.isSeparated
  have : IsProjective p := MorphismProperty.of_isPullback sq inferInstance
  obtain ⟨_, ha⟩ := IsProjective.exists_isAmple p
  have := ha.compactSpace
  have := ha.isSeparated
  obtain ⟨m, hm, he⟩ := h.exists_eff_div (j.lineMap A)
  rw [← map_pow, ← map_div] at he
  let x : Sp K := Classical.ofNonempty
  obtain ⟨d, hd, s, hs, hx, hu⟩ := hM.exists_affine (i x)
  have hr := eff_restrict sq he hu.fromSpec (by
    rw [hu.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y x]
    exact hs.mem_unitOpen.mpr hx)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (extend_eff (hs.pull f) _ (by
    rw [← hs.preimage_unitOpen, Scheme.Pullback.range_fst, hu.range_fromSpec]
    rfl) hr)
  obtain ⟨q, hq, gg⟩ := ((eventually_ge_atTop n).and hM.eventually_globallyGenerated).exists
  refine ⟨d * q, by rw [mul_comm, pow_mul]; exact gg.pow d, ?_⟩
  apply (big_iff_exists_eff_div hA.big).mpr
  refine ⟨m, hm, ?_⟩
  rw [mul_comm L, mul_pow, pow_mul, map_pow, ← pow_mul, mul_div_assoc]
  exact hn _ (hq.trans (Nat.le_mul_of_pos_right q hm))

omit [IsProjective f] in
lemma exists_mark {k : Type} [Field k] [CharZero k] [CompactSpace S]
    {c : S ⟶ Sp k} [QuasiCompact (f ≫ c)]
    {ι : Type} {D : ι → X.IdealSheafData} (snc : (f ≫ c).SNC D)
    {M : S.Line} (gg : M.GloballyGenerated) :
    ∃ (s : S.Raw) (J : X.IdealSheafData), M.Reg s ∧
      (∀ x, J.stalk x = Ideal.span {f.rawMap s x}) ∧
      (f ≫ c).SNC (Option.elim · J D) := by
  obtain ⟨σ, _, t, ht⟩ := gg.exists_generates
  let := Fintype.ofFinite σ
  have : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  obtain ⟨a, J, eq, h⟩ := (snc.bertiniCharZero (reg_zero _)
    (fun i => (ht.reg i).pull f) (fun x => by
      obtain ⟨i, hi⟩ := ht.exists_isUnit (f x)
      exact ⟨i, hi.map (f.mapOs x)⟩)).exists
  refine ⟨_, J, c.reg_sum_spCoord ht.reg a, ?_, h⟩
  simpa only [map_sum, map_mul, zero_add, Scheme.Hom.comp_spCoord] using eq


variable {k : Type} [Field k]

/-- Add a vertical boundary, making the total space log general type if
its log canonical line pulls back big on the generic fibre. -/
lemma vertical [CharZero k] [IrreducibleSpace X] [IrreducibleSpace Y]
    {c : S ⟶ Sp k} [IsProjective c]
    {D : Set X} (snc : SNC (f ≫ c) D) (sq : IsPullback j p f i)
    (h : Big (j.lineMap (logCanonical (f ≫ c) D))) :
    ∃ B : Set S, IsClosed B ∧ B ≠ Set.univ ∧
      SNC (f ≫ c) (D ∪ f ⁻¹' B) ∧ Big (logCanonical (f ≫ c) (D ∪ f ⁻¹' B)) := by
  obtain ⟨_, hA⟩ := IsProjective.exists_isAmple (f ≫ c)
  obtain ⟨M, hM⟩ := IsProjective.exists_isAmple c
  have := hM.compactSpace
  have := IsProjective.isProper (f ≫ c)
  obtain ⟨q, gg, hb⟩ := vertical_big hA sq h hM
  obtain ⟨ι, E, hE, he⟩ := snc
  obtain ⟨s, J, hs, hj, snc⟩ := exists_mark hE gg
  let B : Set S := (S.unitOpen s : Set S)ᶜ
  have cut : Cuts J (f.lineMap (M ^ q)) (f.rawMap s) := ⟨hs.pull f, hj⟩
  have e x : x ∈ D ∪ f ⁻¹' B ↔ ∃ i : Option ι, x ∈ (i.elim J E).support := by
    rw [Set.mem_union, he, or_comm, Option.exists]
    apply or_congr _ Iff.rfl
    change f x ∉ S.unitOpen s ↔ x ∈ J.support
    rw [hs.mem_unitOpen, ← f.isUnit_rawMap, cut.isUnit_iff, not_not]
  have plus : SNC (f ≫ c) (D ∪ f ⁻¹' B) := ⟨_, _, snc, e⟩
  refine ⟨B, (S.unitOpen s).isOpen.isClosed_compl, ?_, plus, ?_⟩
  · obtain ⟨x, hx⟩ := plus.dense_compl.nonempty
    exact fun h => hx (Or.inr (show f x ∈ B from h.symm ▸ Set.mem_univ _))
  apply hb.of_isomorphic
  unfold logCanonical
  rw [mul_assoc]
  refine Isomorphic.mul (Isomorphic.refl _) ?_
  have old : SNC (f ≫ c) D := ⟨_, _, hE, he⟩
  have hcut := (cuts_boundary old.isCartier).mul cut
  have := hE.finite
  let := Fintype.ofFinite ι
  have eq : boundaryIdeal D * J = boundaryIdeal (D ∪ f ⁻¹' B) := by
    rw [boundaryIdeal_eq_prod hE he, boundaryIdeal_eq_prod snc e, Fintype.prod_option, mul_comm]
    rfl
  rw [eq] at hcut
  exact hcut.isomorphic (cuts_boundary plus.isCartier) plus.isCartier

end vertical

/-! ### Restriction of the log canonical line -/

lemma line_spec (L : (Sp K).Line) : L.Isomorphic 1 := by
  let x : Sp K := Classical.ofNonempty
  obtain ⟨u, hu⟩ := L.exists_frame' x
  have reg : L.Reg (u : (Sp K).Raw) := fun y => (Subsingleton.elim x y) ▸ hu
  exact Isomorphic.symm ⟨u, (mul_one _).trans reg.eq_principal.symm⟩

variable {k : Type} [Field k] [CharZero k]

lemma generic_log (cc : CanonicalSpec)
    [IsIntegral X] [IsIntegral S] [IsIntegral Y]
    {c : S ⟶ Sp k} [Smooth c] {f : X ⟶ S} [LocallyOfFiniteType f]
    {D : Set X} (snc : SNC (f ≫ c) D)
    {i : Sp K ⟶ S} (hi : IsGenericInclusion i)
    {j : Y ⟶ X} {p : Y ⟶ Sp K} (sq : IsPullback j p f i) :
    SNC p (j ⁻¹' D) ∧
      (j.lineMap (logCanonical (f ≫ c) D)).Isomorphic (logCanonical p (j ⁻¹' D)) := by
  have := snc.smooth
  have old := snc.isCartier
  obtain ⟨ι, E, hE, hD⟩ := snc
  have := hE.finite
  let U : X.Opens := ⟨{x | f.SNCAt x E}, Scheme.Hom.isOpen_sncAt⟩
  have good (y : Y) : f.SNCAt (j y) E := generic_sncAt c
    (by rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply, hi.apply_eq]) (hE.sncAt _)
  have hp : p.SNC (fun k => (E k).comap j) :=
    Scheme.Hom.snc_iff.mpr fun y => (good y).baseChange sq
  have plus : SNC p (j ⁻¹' D) := ⟨_, _, hp, supports_comap hD j⟩
  unfold logCanonical
  rw [map_mul]
  refine ⟨plus, Isomorphic.mul ?_ (boundaryLine_comap_of_eq j old plus.isCartier
    (boundaryIdeal_preimage hE hD hp)).symm⟩
  obtain ⟨v, hv⟩ : ∃ v, v ≫ U.ι = j :=
    ⟨_, IsOpenImmersion.lift_fac U.ι j
      (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y, rfl⟩; exact good y)⟩
  have : Nonempty U := Nonempty.map v inferInstance
  have sq' : IsPullback v p (U.ι ≫ f) i := by
    let upper : IsPullback v (𝟙 Y) U.ι j := .of_vert_isIso_mono ⟨by simp [hv]⟩
    simpa using upper.paste_vert sq
  have : Smooth (U.ι ≫ f) := ((Scheme.Hom.snc_iff_on (D := E) U).mpr (fun _ hx => hx)).smooth
  rw [← hv, Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]
  apply ((cc.canonical_precomp U.ι (constRdim (f ≫ c))).symm.pull v).trans
  rw [← Category.assoc]
  apply ((cc.canonical_comp (constRdim (U.ι ≫ f)) (constRdim c)).pull v).trans
  rw [map_mul, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, sq'.w,
    Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]
  simpa using (cc.canonical_baseChange sq' (constRdim _)).symm.mul
    ((line_spec (i.lineMap (canonical c))).pull p)

end OAI.NumberTheory.Vojta.Geometry.Mark

namespace OAI.NumberTheory.Vojta.Geometry.Mark

public theorem marking (cc : CanonicalSpec) (exc : ExceptionalLocusTheorem) : TotalSpaceMarking := by
  intro k K _ _ _ _ C _ c _ _ _ i hi X p _ _ D hD hne hlog
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  -- Closure and resolution.
  obtain ⟨Z, π, j, F, hπ, hZ, hj, sq, hF, rfl⟩ := geom_model c hi p hD
  have hF' : F ≠ Set.univ := by rintro rfl; exact hne rfl
  have := GeometricallyIntegral.isIntegral_of_subsingleton (π ≫ c)
  have := GeometricallyIntegral.isIntegral_of_subsingleton p
  have := IsProjective.isProper (π ≫ c)
  obtain ⟨Y, g, hy, hp, bir, snc⟩ := exists_resolves (π ≫ c) hF hF'
  have := IsProjective.of_comp g (π ≫ c)
  have := IsProjective.isProper (g ≫ π)
  rw [← Category.assoc] at snc
  -- Over the generic point it still resolves.
  let a := pullback.fst g j
  let b := pullback.snd g j
  have sq₀ : IsPullback a b g j := .of_hasPullback _ _
  have sq' := sq₀.paste_vert sq
  have := hi.flat
  have := hi.isPreimmersion
  have : QuasiCompact i := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  have : Flat j := MorphismProperty.of_isPullback sq.flip inferInstance
  have bir' := bir.baseChange sq₀
  have := bir'.isDominant
  have := b.denseRange.nonempty
  have : IsPreimmersion a := MorphismProperty.of_isPullback sq'.flip inferInstance
  have : QuasiCompact a := MorphismProperty.of_isPullback sq'.flip inferInstance
  have := isIntegral_of_flatMono a
  obtain ⟨snc', iso⟩ := generic_log cc snc hi sq'
  have eq : a ⁻¹' (g ⁻¹' F) = b ⁻¹' (j ⁻¹' F) := by
    exact congrArg (fun (t : pullback g j ⟶ Z) => t ⁻¹' F) sq₀.w
  rw [eq] at snc' iso
  have res : Resolves p (j ⁻¹' F) b := ⟨inferInstance, inferInstance, bir', snc'⟩
  -- Thus the log canonical line restricts big. Add verticals.
  have big := iso.big_iff.mpr (((exc p hD hne).big_iff res).mpr hlog)
  obtain ⟨J, hJ, hJ', sncPlus, bigPlus⟩ := vertical snc sq' big
  let B := F ∪ π ⁻¹' J
  have eqB : j ⁻¹' B = j ⁻¹' F := by
    have hnot : genericPoint C ∉ J := fun h => hJ'
      (Set.eq_univ_of_forall (fun y => (genericPoint_specializes y).mem_closed hJ h))
    ext x
    change j x ∈ F ∨ π (j x) ∈ J ↔ _
    rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply, hi.apply_eq, or_iff_left hnot]
    rfl
  have hB : IsClosed B := hF.union (hJ.preimage π.continuous)
  have hB' : B ≠ Set.univ := fun e => hne (by rw [← eqB, e]; rfl)
  refine ⟨Z, π, j, B, hπ, hZ, hj, sq, hB, hB', eqB, (exc _ hB hB').geom_iff.mpr ?_⟩
  have eqg : g ⁻¹' F ∪ (g ≫ π) ⁻¹' J = g ⁻¹' B := rfl
  rw [eqg, Category.assoc] at sncPlus bigPlus
  exact ⟨Y, g, ⟨hy, hp, bir, sncPlus⟩, bigPlus⟩

end OAI.NumberTheory.Vojta.Geometry.Mark
