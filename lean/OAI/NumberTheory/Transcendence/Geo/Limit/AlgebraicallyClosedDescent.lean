module

public import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
public import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
public import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
public import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# Descent along extensions of algebraically closed fields

Spread a finitely presented morphism over a finitely generated subalgebra
and pull back along a rational point of that subalgebra. This descends
smoothness and quasi-projectivity from a field extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Geo.Limit

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Spread

universe u

section

variable (P : MorphismProperty Scheme.{u}) [Spreads P] [P.IsStableUnderBaseChange]
  {k : Type u} (L : Type u) [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

lemma of_baseChange_algClosed {X : Scheme.{u}} (f : X ⟶ Sp k) [IsFP f]
    (h : P (pullback.snd f (Sp.map (algebraMap k L)))) : P f := by
  classical
  let R := RingTower.fg k L
  let B := R.spec
  let b : k →+* R.obj ⊥ := algebraMap k (Algebra.adjoin k ((⊥ : Finset L) : Set L))
  let gb : B.obj ⊥ ⟶ Sp k := Sp.map b
  let g : ∀ j, B.obj j ⟶ Sp k := fun j =>
    Sp.map ((R.map (show ⊥ ≤ j from bot_le)).hom.comp b)
  have hg : B.Natural (Tower.const _ (Sp k)) g := by
    intro j j' e
    change _ = _ ≫ 𝟙 _
    have ge (i) : g i = B.map bot_le ≫ gb := Sp.map_comp ..
    rw [Category.comp_id, ge, ge, ← Category.assoc, B.map_comp]
  let A := Tower.pb (Tower.cartesian_const f).natural hg
  let f' : ∀ j, A.obj j ⟶ B.obj j := fun j => pullback.snd f (g j)
  have hf : A.Cartesian B f' := Tower.Cartesian.pb_snd hg (Tower.cartesian_const f)
  have : A.Good := hf.good_of_qcqs
    (fun j => inferInstanceAs (QuasiCompact (pullback.snd f (g j))))
    (fun j => inferInstanceAs (QuasiSeparated (pullback.snd f (g j))))
  change P (f' ⊤) at h
  obtain ⟨i,ne,hi⟩ := (hf.spread P
    (fun j => inferInstanceAs (LocallyOfFinitePresentation (pullback.snd f (g j)))) h).exists_stage
  have : LocallyOfFiniteType (g i) := by
    lift i to Finset L using ne
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (RingTower.finiteType_fg k L i))
  let z : B.obj ⊤ := IsLocalRing.closedPoint L
  obtain ⟨⟨p,hp⟩, -⟩ := (g i).exists_geom_of_locallyClosed (K := k) ⟨𝟙 _⟩
    ⟨B.map le_top z, Set.mem_univ _⟩ isOpen_univ.isLocallyClosed
  have ep : p.hom ≫ g i = 𝟙 _ := congrArg Scheme.pt.hom hp
  have sq : IsPullback (𝟙 _) f f (p.hom ≫ g i) := by
    rw [ep]
    exact .of_horiz_isIso ⟨by simp⟩
  exact MorphismProperty.of_isPullback (sq.of_right' (.of_hasPullback ..)) hi

end

/-- Smoothness and quasi-projectivity descend along a field extension of an
algebraically closed field. -/
theorem smooth_quasiProjective_of_baseChange {k L : Type} [Field k] [IsAlgClosed k]
    [Field L] [Algebra k L] (S : SchFT k)
    (hs : Smooth (pullback.snd S.π (Sp.map (algebraMap k L))))
    (hp : IsQuasiProjective (pullback.snd S.π (Sp.map (algebraMap k L)))) :
    Smooth S.π ∧ IsQuasiProjective S.π := by
  have : LocallyOfFinitePresentation S.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsFP S.π := .mk
  exact ⟨of_baseChange_algClosed _ _ _ hs, of_baseChange_algClosed _ _ _ hp⟩

end OAI.NumberTheory.Transcendence.Geo.Limit
