module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Constituent.Clifford
public import OAI.NumberTheory.Langlands.GaloisReciprocity.PartingAPI
public import OAI.NumberTheory.Langlands.QpBar
import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Lift
import OAI.NumberTheory.Langlands.CoefficientComparison
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Killing the projective obstruction

We apply the square lifting lemma (`BlochKato.GCC.Sameness.Lift`, shared with
compact-group extensions), with Parting for the arithmetic. To reuse
this exact Circle-valued lemma for a p-adic type, identify the group
of scalars, **purely abstractly**, with Circle. Continuity of the
resulting representation isn't needed here: later (over our number field)
it even embeds in a geometric representation.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Constituent

open FRep BlochKato.GCC.Sameness

open scoped Real

/-- Purely abstract! Lets us reuse the obstruction-killing argument exactly. -/
private theorem scalar_equiv : Nonempty (Circle ≃* ℂˣ) := by
  obtain ⟨e, he⟩ : ∃ e : ℝ ≃+ ℂ, e (2 * π) = 2 * π * Complex.I := by
    obtain ⟨s⟩ : Nonempty (ℝ ≃ₗ[ℚ] ℂ) :=
      Module.nonempty_linearEquiv_iff_rank_eq.mpr (by
        rw [Real.rank_rat_real, Complex.rank_rat_complex])
    have h : s (2 * π) ≠ 0 := (map_ne_zero_iff _ s.injective).mpr (by positivity)
    let a := (2 * (π : ℂ) * Complex.I) / s (2 * π)
    have ha : a ≠ 0 :=
      div_ne_zero (mul_ne_zero (by exact_mod_cast show 2 * π ≠ 0 by positivity)
        Complex.I_ne_zero) h
    exact ⟨s.toAddEquiv.trans (LinearEquiv.smulOfNeZero ℂ ℂ a ha).toAddEquiv,
      div_mul_cancel₀ _ h⟩
  let f : ℝ →+ Additive ℂˣ := {
    toFun := fun r => Additive.ofMul (Units.mk0 _ (Complex.exp_ne_zero (e r)))
    map_zero' := Additive.toMul.injective <| Units.ext (show Complex.exp (e 0) = 1 by simp)
    map_add' := fun r s => Additive.toMul.injective <|
      Units.ext (show Complex.exp (e (r + s)) = _ by rw [map_add, Complex.exp_add]; rfl)
  }
  have hf : Function.Surjective f := by
    intro u
    exact ⟨e.symm (Complex.log u.toMul), Additive.toMul.injective (Units.ext
      (by change Complex.exp (e _) = _; rw [e.apply_symm_apply,
        Complex.exp_log u.toMul.ne_zero]))⟩
  have hk : f.ker = Circle.expHom.ker := by
    ext r
    change (f r).toMul = 1 ↔ Circle.exp r = 1
    rw [Units.ext_iff]
    change Complex.exp (e r) = 1 ↔ _
    simp_rw [Complex.exp_eq_one_iff, Circle.exp_eq_one, ← he, ← zsmul_eq_mul, ← map_zsmul,
      e.injective.eq_iff]
  let e₁ := QuotientAddGroup.quotientKerEquivOfSurjective f hf
  let e₂ := QuotientAddGroup.quotientKerEquivOfSurjective Circle.expHom Circle.exp_surjective
  exact ⟨MulEquiv.toAdditive.symm
    (e₂.symm.trans ((QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans e₁))⟩

section

variable {k G : Type} [Field k] [Group G]

private theorem scalar_schur [IsAlgClosed k] (e : Circle ≃* kˣ) {X : FRep k G}
    (hx : X.Simple) :
    ∃ s : Circle →* (Module.End k X)ˣ, Function.Injective s ∧
      (∀ z a, s z * a = a * s z) ∧
      (∀ a, (∀ g, a * X.ρ.asGroupHom g = X.ρ.asGroupHom g * a) → a ∈ Set.range s) := by
  have := hx.nontrivial
  let m := algebraMap k (Module.End k X)
  refine ⟨(Units.map m.toMonoidHom).comp e.toMonoidHom,
    (Units.map_injective m.injective).comp e.injective,
    fun z a => Units.ext (Algebra.commutes _ _), fun a h => ?_⟩
  obtain ⟨r, hr⟩ := hx.exists_smul_of_commutes a (fun g => Units.ext_iff.mp (h g))
  have eq : m r = a := by rw [hr]; exact Algebra.algebraMap_eq_smul_one r
  have nr : r ≠ 0 := by
    rintro rfl
    rw [map_zero] at eq
    exact a.ne_zero eq.symm
  refine ⟨e.symm (Units.mk0 r nr), Units.ext ?_⟩
  change m ↑(e (e.symm _)) = _
  rwa [e.apply_symm_apply]

variable {N : Subgroup G} [N.Normal] (i : Irr k N)

/-- First view the type as a representation on a subgroup of its
stabilizer. -/
private abbrev onKernel : FRep k (N.subgroupOf i.inertia) :=
  i.out.comp (Subgroup.subgroupOfEquivOfLe i.le_inertia).toMonoidHom

private theorem compatibility (g : i.inertia) :
    ∃ a, Lift.Compat (onKernel i).ρ.asGroupHom g a := by
  have fix := (i.mem_inertia g.val).mp g.prop
  obtain ⟨t⟩ := (i.smul_eq_iff i g.val).mp fix
  let u : Module.End k i.out := t.toLinearEquiv.toLinearMap
  have hu : IsUnit u := (Module.End.isUnit_iff _).mpr t.toLinearEquiv.bijective
  refine ⟨hu.unit, ?_⟩
  intro x y h
  let b := Subgroup.subgroupOfEquivOfLe i.le_inertia
  have eq : MulAut.conjNormal g.val⁻¹ (b y) = b x := Subtype.ext (by
    rw [MulAut.conjNormal_apply, inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul]
    exact congrArg Subtype.val h.symm)
  refine Units.ext (LinearMap.ext (fun v => ?_))
  change u (i.out.ρ (b x) v) = i.out.ρ (b y) (u v)
  rw [← eq]
  exact t.comm (b y) v

/-- Suppose a finite quotient A cuts deeply enough to see G/N. Any
refinement B settling its scalar obstructions lets us extend our type;
we ask for agreement on ker(G → B). -/
private theorem square [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [IsAlgClosed k] (e : Circle ≃* kˣ)
    (no : IsOpen (N : Set G))
    {A B : Type} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [DiscreteTopology A] [DiscreteTopology B]
    (q : G →* A) (cq : Continuous q) (ker : q.ker ≤ N)
    (p : G →* B) (cp : Continuous p)
    (u : B →* A) (comm : ∀ g, u (p g) = q g) (split : Parting.Splits u) :
    ∃ (l : p.ker ≤ N) (T : FRep k i.inertia),
      (T.comp (Subgroup.inclusion (l.trans i.le_inertia))).Iso
        (i.out.comp (Subgroup.inclusion l)) := by
  have o := Subgroup.isOpen_mono i.le_inertia no
  have : CompactSpace i.inertia := isCompact_iff_compactSpace.mp
    (i.inertia.isClosed_of_isOpen o).isCompact

  -- Work on the stabilizer. R and its preimage are the bottom
  -- corners of the square; at the top we use the identity.
  let w := q.comp i.inertia.subtype
  let R := w.range
  let f := (p.comp i.inertia.subtype).codRestrict (R.comap u) fun g =>
    show u (p g.val) ∈ R by rw [comm]; exact ⟨g, rfl⟩
  have kw : w.rangeRestrict.ker ≤ N.subgroupOf i.inertia :=
    fun g h => ker (congrArg Subtype.val (show w.rangeRestrict g = 1 from h))

  let X := onKernel i
  have hx : X.Simple := i.simple_out.comp_of_surjective
    (Subgroup.subgroupOfEquivOfLe i.le_inertia).surjective
  obtain ⟨s, inj, central, schur⟩ := scalar_schur e hx

  -- We're only using the algebraic conclusion of this lemma. Put
  -- indiscrete topology on GL; recover continuity in the application.
  let : TopologicalSpace (Module.End k X)ˣ := ⊤
  have : IndiscreteTopology (Module.End k X)ˣ := ⟨rfl⟩
  have : IsTopologicalGroup (Module.End k X)ˣ := {
    continuous_mul := continuous_of_indiscreteTopology
    continuous_inv := continuous_of_indiscreteTopology }
  obtain ⟨D, -, agrees⟩ := Lift.extendOver w.rangeRestrict
    ((cq.comp continuous_subtype_val).subtype_mk _) w.rangeRestrict_surjective
    _ (no.preimage continuous_subtype_val) kw X.ρ.asGroupHom
    continuous_of_indiscreteTopology (compatibility i) s continuous_of_indiscreteTopology
    inj central schur (Parting.restrict R u)
    (fun c _ h => (split R c h).imp fun _ b => ⟨continuous_of_discreteTopology, b⟩)
    (.id i.inertia) continuous_id f ((cp.comp continuous_subtype_val).subtype_mk _)
    (fun g => Subtype.ext (comm _).symm)

  have l : p.ker ≤ N := fun g h =>
    ker (show q g = 1 by rw [← comm, show p g = 1 from h, map_one])
  let T := FRep.of ((Units.coeHom _).comp D)
  refine ⟨l, T, ⟨FRep.Equiv.mkOf _ _ (LinearEquiv.refl k X) ?_⟩⟩
  intro g v
  let a := Subgroup.inclusion (l.trans i.le_inertia) g
  have fa : f a = 1 := Subtype.ext g.prop
  exact DFunLike.congr_fun (Units.ext_iff.mp (agrees a fa ⟨a, l g.prop⟩ rfl)) v

end

variable {p : ℕ} [Fact p.Prime]

/-- The subgroup contains inertia at given places. -/
@[expose]
def Protect (s : Finset (FinPlace ℚ)) (N : Subgroup (AbsGal ℚ)) : Prop :=
  ∀ v ∈ s, ∀ g ∈ AbsGal.inertia v.Comp, v.loc.galMap g ∈ N

theorem Stationary.extension [PartingAPI]
    {N : Subgroup (AbsGal ℚ)} [N.Normal]
    {i : Irr (QpBar p) N} (h : Stationary i)
    (no : IsOpen (N : Set (AbsGal ℚ))) {s : Finset (FinPlace ℚ)} (hn : Protect s N) :
    ∃ (M : Subgroup (AbsGal ℚ)) (_ : M.Normal) (l : M ≤ N)
        (T : FRep (QpBar p) i.inertia), Protect s M ∧ Extends l T := by
  let q := QuotientGroup.mk' N
  have cq : Continuous q := QuotientGroup.continuous_mk
  have ker : q.ker = N := QuotientGroup.ker_mk' _
  have unr : Parting.Unram q s := show Protect s q.ker by rwa [ker]
  have := QuotientGroup.discreteTopology_iff.mpr no
  have := N.quotient_finite_of_isOpen no
  obtain ⟨B, _, _, _, _, f, u, cf, -, comm, protect, split⟩ := PartingAPI.cut q cq s unr
  obtain ⟨e⟩ := scalar_equiv
  obtain ⟨c⟩ := exists_padic_complex_equiv p
  obtain ⟨l, T, a⟩ := square i (e.trans (Units.mapEquiv c.symm.toMulEquiv))
    no q cq ker.le f cf u comm split
  exact ⟨f.ker, inferInstance, l, T, protect, h, (isOpen_discrete {1}).preimage cf, a⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Constituent
