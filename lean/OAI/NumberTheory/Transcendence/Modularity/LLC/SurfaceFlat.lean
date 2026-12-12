module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.SurfaceCoheight
import OAI.NumberTheory.Transcendence.Shared.Serre
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-! # Serre criterion and miracle flatness -/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Surface

variable {X Y : Scheme.{0}}

open Shared

lemma dim_os (x : X) : ringKrullDim (X.Os x) = Order.coheight x := ringKrullDim_stalk_eq_coheight _

private lemma cm (f : X ⟶ Y) [LocallyQuasiFinite f] [Flat f]
    (hr : ∀ y, IsRegularLocalRing (Y.Os y)) (x : X) : CohenMacaulay (X.Os x) := by
  have := hr (f x)
  let := (f.mapOs x).toAlgebra
  have : Module.Flat (Y.Os (f x)) (X.Os x) := Flat.stalkMap f x
  have : IsLocalHom (algebraMap (Y.Os (f x)) (X.Os x)) := inferInstanceAs (IsLocalHom (f.mapOs x))
  exact (CohenMacaulay.of_regular (Y.Os (f x))).of_flat_equal_dim
    (by rw [dim_os, dim_os, coheight_map f])

private lemma normal_equiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    (IsDomain A ∧ IsIntegrallyClosed A) → (IsDomain B ∧ IsIntegrallyClosed B) := by
  rintro ⟨_, _⟩
  exact ⟨MulEquiv.isDomain _ e.symm.toMulEquiv, IsIntegrallyClosed.of_equiv e⟩

private lemma iso_eq {x : X} {y : Y} (e : X.Os x ≃+* Y.Os y) :
    Order.coheight x = Order.coheight y := by
  rw [← WithBot.coe_inj, ← dim_os, ← dim_os]
  exact ringKrullDim_eq_of_ringEquiv e

lemma normal_iff (i : X ⟶ Y) [Flat i] [SurjectiveOnStalks i] (x : X) :
    NormalAt Y (i x) ↔ NormalAt X x := by
  let e := RingEquiv.ofBijective _ (i.bijective_mapOs_flat x)
  exact ⟨normal_equiv e, normal_equiv e.symm⟩

variable {R : Type} [CommRing R] [IsDedekindDomain R]

/-- Serre criterion over the line, for the finite flat case. -/
lemma normal (j : X ⟶ ProjectiveLine (Sp R)) [IsFinite j] [Flat j]
    (h : ∀ x, Order.coheight x ≤ 1 → NormalAt X x) : IsNormal X := by
  have := LocallyOfFiniteType.isLocallyNoetherian (ProjectiveLine.π (Sp R))
  have := LocallyOfFiniteType.isLocallyNoetherian j
  intro x
  apply (cm j regular_line x).normal
  intro p _ hp
  let i := (X.ptOs x).hom
  let y : Sp (X.Os x) := ⟨p, inferInstance⟩
  have : SurjectiveOnStalks i := inferInstanceAs (SurjectiveOnStalks (X.fromSpecStalk x))
  refine normal_equiv (StructureSheaf.stalkIso _ y).symm.toRingEquiv
    ((normal_iff i y).mp (h _ ?_))
  rw [iso_eq (RingEquiv.ofBijective _ (i.bijective_mapOs_flat y)),
    ← idealHeight_eq_coheight]
  exact hp

open IsLocalRing in
private lemma fiber {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B]
    (g : A →+* B) (q : g.QuasiFinite) :
    ringKrullDim (B ⧸ Ideal.map g (maximalIdeal A)) ≤ 0 := by
  let := g.toAlgebra
  have : Algebra.QuasiFinite A B := q
  let K := ResidueField A
  have : Module.Finite K (TensorProduct A K B) := Module.Finite.of_quasiFinite
  have := IsArtinianRing.of_finite K (TensorProduct A K B)
  change ringKrullDim (B ⧸ Ideal.map (algebraMap A B) _) ≤ _
  rw [ringKrullDim_eq_of_ringEquiv
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (maximalIdeal A)).toRingEquiv.trans
      (Algebra.TensorProduct.comm A B K).toRingEquiv)]
  simpa using Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 0 (TensorProduct A K B))

lemma normal_line : IsNormal (ProjectiveLine (Sp R)) := by
  apply normal (𝟙 (ProjectiveLine (Sp R)))
  intro x h
  have := regular_line x
  exact (CohenMacaulay.normal_iff_regular (by rw [dim_os]; exact_mod_cast h)).mpr this

lemma flat (j : X ⟶ ProjectiveLine (Sp R)) [IsFinite j]
    (n : IsNormal X) (hj : ∀ x, IsMax x → IsMax (j x)) : Flat j := by
  have := LocallyOfFiniteType.isLocallyNoetherian (ProjectiveLine.π (Sp R))
  have := LocallyOfFiniteType.isLocallyNoetherian j
  rw [Flat.iff_flat_stalkMap]
  intro x
  obtain ⟨_, _⟩ := n x
  have := regular_line (j x)
  have cm : CohenMacaulay (X.Os x) :=
    .of_normal (by rw [dim_os]; exact WithBot.coe_le_coe.mpr (coheight_finite j x))
  apply cm.miracle (j.mapOs x)
  refine (add_le_add le_rfl (fiber _ (j.quasiFiniteAt x))).trans ?_
  rw [add_zero, dim_os, dim_os, coheight j normal_line hj]

end OAI.NumberTheory.Transcendence.Modularity.LLC.Surface
