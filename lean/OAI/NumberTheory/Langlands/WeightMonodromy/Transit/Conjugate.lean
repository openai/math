module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Torus
import OAI.NumberTheory.Langlands.WeightMonodromy.Transit.Motion
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Conjugacy of maximal tori

After conjugation two tori have a common clean element and thus
commute. Their product diagonalizes as well; take its Zariski closure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Transit

set_option autoImplicit false

open Set Function Module Langlands LAG Langlands.WeightMonodromy Degree

open MulAut

variable {k G : Type} [Field k] [Group G] [Coord k G]
  {X : FRep k G} {T U : Subgroup G} {ι : Type}

private theorem Frame.span_eig (F : Frame X T ι) :
    ⨆ a, End.eigenspace (X.ρ F.t) a = ⊤ := by
  apply top_unique
  rw [← F.b.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact (le_iSup (End.eigenspace (X.ρ F.t)) (F.w i F.t))
    (End.mem_eigenspace_iff.mpr (F.diag i _))

private theorem Frame.eig (F : Frame X T ι) {a : k} {v : X}
    (hv : v ∈ End.eigenspace (X.ρ F.t) a) (s : T) :
    ∃ c : k, X.ρ s v = c • v := by
  by_cases h : v = 0
  · exact ⟨0, by rw [h, map_zero, smul_zero]⟩
  obtain ⟨i, hi⟩ := exists_coord F.b h
  have eq := End.mem_eigenspace_iff.mp hv
  exact ⟨F.w i s, F.diag.eig s fun j hj =>
    congrFun (F.sep ((F.diag.ident hj (i := F.t) eq).trans (F.diag.ident hi eq).symm)) s⟩

variable [RegularGroup k G]

/-- If a torus commutes with a maximal torus, it's contained in that torus. -/
theorem le_of_commute (hf : Injective X.ρ) (hx : X.Algebraic)
    (ht : Torus X T) (hu : Maximal (Torus X) U)
    (com : ∀ (t : T) (u : U), Commute (t : G) (u : G)) :
    T ≤ U := by
  let f : T × U →* G := {
    toFun := fun p => p.1 * (p.2 : G)
    map_one' := one_mul _
    map_mul' p q := (com q.1 p.2).mul_mul_mul_comm _ _
  }
  let V := zClosureGroup k f.range
  have t : T ≤ V := fun x h =>
    le_zClosureGroup ⟨(⟨x, h⟩, 1), mul_one _⟩
  have u : U ≤ V := fun x h =>
    le_zClosureGroup ⟨(1, ⟨x, h⟩), one_mul _⟩
  have ir : ZIrred k (univ : Set (T × U)) := by
    rw [← univ_prod_univ]
    exact (zIrred_univ_subtype_iff.mpr ht.irred).prod (zIrred_univ_subtype_iff.mpr hu.1.irred)
  have reg : Regular k f :=
    (regular_subtype_val.comp regular_fst).mul (regular_subtype_val.comp regular_snd)
  refine t.trans (hu.2 ⟨zClosed_zClosureGroup, (ir.range reg).zClosure, ?_⟩ u)
  -- Simultaneous eigenvectors for T and U span
  obtain ⟨_, _, ⟨F⟩⟩ := frame_exists hf hx ht
  obtain ⟨_, _, ⟨H⟩⟩ := frame_exists hf hx hu.1
  apply supports_of_span
  rw [← F.span_eig]
  refine iSup_le fun a => ?_
  have maps := End.mapsTo_genEigenspace_of_comm ((com F.t H.t).map X.ρ) a 1
  rw [Submodule.eq_iSup_inf_genEigenspace (p := End.eigenspace (X.ρ F.t) a)
    (f := X.ρ H.t) 1 (fun _ h => maps h) H.span_eig]
  refine iSup_le fun b v hv => Submodule.subset_span ?_
  -- And their lines are preserved even by V
  let S : Submodule k (End k X) :=
    Submodule.comap (LinearMap.applyₗ v) (Submodule.span k {v})
  have le : (V : Set G) ⊆ X.ρ ⁻¹' (S : Set (End k X)) := by
    refine zClosure_minimal ?_ ((zClosed_submodule k S).preimage hx.regular)
    rintro _ ⟨⟨x, y⟩, rfl⟩
    obtain ⟨c, hc⟩ := F.eig hv.1 x
    obtain ⟨d, hd⟩ := H.eig hv.2 y
    change X.ρ ((x : G) * (y : G)) v ∈ Submodule.span k {v}
    rw [map_mul, End.mul_apply, hd, map_smul, hc, smul_smul, Submodule.mem_span_singleton]
    exact ⟨_, rfl⟩
  have ev (z : V) : X.ρ z v ∈ Submodule.span k {v} := le z.property
  choose w ew using fun z => Submodule.mem_span_singleton.mp (ev z)
  exact ⟨w, trivial, fun z => (ew z).symm⟩

theorem transport (ht : Torus X T) (g : G) :
    Torus X (T.map (conj g).toMonoidHom) ∧
    Nat.card (weights X (T.map (conj g).toMonoidHom).subtype) =
      Nat.card (weights X T.subtype) := by
  let S := T.map (conj g).toMonoidHom
  let e : T ≃* S := (conj g).subgroupMap T
  let h := fun (χ : T → k) => χ ∘ e.symm
  let L : X ≃ₗ[k] X := LinearMap.GeneralLinearGroup.toLinearEquiv (X.ρ.asGroupHom g)
  obtain ⟨_, b, w, d, -⟩ := ht.split
  have d' : Diag X S.subtype (b.map L) (h ∘ w) := by
    intro i s
    obtain ⟨t, rfl⟩ := e.surjective s
    rw [Basis.map_apply]
    change X.ρ (g * T.subtype t * g⁻¹) (X.ρ g (b i)) =
      w i (e.symm (e t)) • X.ρ g (b i)
    rw [← End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, End.mul_apply, d, map_smul,
      e.symm_apply_apply]
  have reg : Regular k (conj g : G → G) := (regular_const.mul regular_id).mul regular_const
  refine ⟨⟨?_, ht.irred.image reg, d'.split⟩, ?_⟩
  · have pre : (S : Set G) = (conj g).symm ⁻¹' (T : Set G) :=
      Set.ext fun _ => Subgroup.mem_map_equiv
    rw [pre]
    exact ht.closed.preimage ((regular_const.mul regular_id).mul regular_const)
  · rw [d'.weights_eq, d.weights_eq, range_comp]
    exact Nat.card_image_of_injective e.symm.surjective.injective_comp_right _

private theorem clean_le (hf : Injective X.ρ) (hx : X.Algebraic)
    (ht : Torus X T) (hu : Maximal (Torus X) U)
    {g x : G} (tx : Clean T x) (ux : Clean U (conj g x)) :
    T.map (conj g).toMonoidHom ≤ U := by
  refine le_of_commute hf hx (transport ht g).1 hu ?_
  rintro ⟨_, t, ht, rfl⟩ u
  exact ux _ ((tx x (Commute.refl x) ⟨t, ht⟩).map (conj g)) u

/-- Over an algebraically closed field, any two maximal tori are conjugate. -/
theorem conjugate [Affine k G] [IsAlgClosed k]
    (hf : Injective X.ρ) (hx : X.Algebraic) (hirr : ZIrred k (univ : Set G))
    (ht : Maximal (Torus X) T) (hu : Maximal (Torus X) U) :
    ∃ g : G, T.map (conj g).toMonoidHom = U := by
  obtain ⟨x, ⟨y, hy⟩, z, hz⟩ :=
    (large hf hx ht.1 hirr).inter_nonempty (large hf hx hu.1 hirr) hirr
  let g := z * y⁻¹
  have eq : conj g (conj y x) = conj z x := by
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right]
  rw [← eq] at hz
  refine ⟨g, le_antisymm (clean_le hf hx ht.1 hu hy hz) ?_⟩
  have le := clean_le hf hx hu.1 ht (g := g⁻¹) hz (by
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    exact hy)
  rw [map_inv] at le
  intro u hu
  exact Subgroup.mem_map_equiv.mpr (le ⟨u, hu, rfl⟩)
