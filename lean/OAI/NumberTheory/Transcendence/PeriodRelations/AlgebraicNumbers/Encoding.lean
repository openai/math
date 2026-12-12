module

public import OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers.PowerBasis
public import OAI.NumberTheory.Transcendence.Arith.Relative

/-!
# Existence and interpretation of number field encodings

For external theorem statements in manuscript 3. In particular

* Box codes exist for every algebraic number and are unambiguous.
* Primitive elements exist. Power basis coefficient lists are
  ordinary lists of coordinates.
* Galois table means an actual table on `Gal(E/K)`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers

open IntermediateField Polynomial

@[simp] lemma length_coeffList (p : ℚ[X]) : (coeffList p).length = p.natDegree + 1 := by
  simp [coeffList]

@[simp] lemma get_coeffList (p : ℚ[X]) (i : ℕ) :
    (coeffList p)[i]?.getD 0 = p.coeff i := by
  rcases lt_or_ge i (coeffList p).length with h | h
  · rw [List.getElem?_eq_getElem h]
    simp [coeffList]
  · rw [List.getElem?_eq_none h]
    rw [length_coeffList] at h
    rw [coeff_eq_zero_of_natDegree_lt h]
    rfl

lemma coeffList_injective : Function.Injective coeffList := by
  intro p q h
  ext i
  rw [← get_coeffList, ← get_coeffList, h]

theorem BoxCode.unique {a b : ℂ} {code} (h : BoxCode a code) (h' : BoxCode b code) :
    a = b := by
  obtain ⟨p,hp,_,ha⟩ := h
  obtain ⟨q,hq,_,hb⟩ := h'
  cases coeffList_injective (hp.trans hq.symm)
  exact (hb _).mp ((ha _).mpr rfl)

private lemma sep {s : Set ℝ} (hs : s.Finite) (x : ℝ) :
    ∃ a b : ℚ, a < x ∧ x < b ∧ ∀ y ∈ s, a < y → y < b → y = x := by
  obtain ⟨u,v,⟨hu,hv⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hs.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (x := x) (by simp))
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hu
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn hv
  refine ⟨a,b,ha',hb,fun y hy hlo hhi => ?_⟩
  by_contra hn
  exact h ⟨ha.trans hlo, hhi.trans hb'⟩ ⟨hy, hn⟩

theorem boxCode_exists_iff (z : ℂ) :
    (∃ code, BoxCode z code) ↔ IsAlgebraic ℚ z := by
  constructor
  · rintro ⟨_, p, _, hp, h⟩
    exact ⟨p, hp.ne_zero, ((h z).mpr rfl).1⟩
  intro hz
  let p := minpoly ℚ z
  have hp : Irreducible p := minpoly.irreducible hz.isIntegral
  obtain ⟨a,b,ha,hb,hr⟩ := sep ((p.rootSet_finite ℂ).image Complex.re) z.re
  obtain ⟨c,d,hc,hd,hi⟩ := sep ((p.rootSet_finite ℂ).image Complex.im) z.im
  refine ⟨(coeffList p, (a,b,c,d)), p, rfl, hp, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨hw, h₁, h₂, h₃, h₄⟩
    have hw' := (mem_rootSet_of_ne hp.ne_zero).mpr hw
    exact Complex.ext (hr _ ⟨_,hw',rfl⟩ h₁ h₂) (hi _ ⟨_,hw',rfl⟩ h₃ h₄)
  · rintro rfl
    exact ⟨minpoly.aeval _ _, ha,hb,hc,hd⟩

theorem Coord.mem {θ z : ℂ} {cs} (h : Coord θ z cs) : z ∈ ℚ⟮θ⟯ := by
  rw [h.2]
  exact sum_mem fun _ _ => mul_mem (by simp) (pow_mem (mem_adjoin_simple_self _ _) _)

theorem coord_power_iff {L : Type*} [Field L] [CharZero L] (p : PowerBasis ℚ L)
    (f : L →ₐ[ℚ] ℂ) (x : L) (cs : List ℚ) :
    Coord (f p.gen) (f x) cs ↔ cs = List.ofFn (p.basis.equivFun x) := by
  rw [Coord, minpoly.algHom_eq _ f.injective, p.natDegree_minpoly]
  by_cases h : cs.length = p.dim
  · rw [h, and_iff_right rfl, ← Fin.sum_univ_eq_sum_range]
    let a (i : Fin p.dim) := cs[i.val]?.getD 0
    have hf : f (p.basis.equivFun.symm a) = ∑ i, a i * (f p.gen)^i.val := by
      simp_rw [Module.Basis.equivFun_symm_apply, map_sum, p.basis_eq_pow,
        Algebra.smul_def, map_mul, map_pow, AlgHom.commutes, eq_ratCast]
    have hcs : List.ofFn a = cs := by
      refine List.ext_getElem (by simp [h]) ?_
      intro i hi hi'
      simp [a, hi']
    change f x = ∑ i, a i * (f p.gen)^i.val ↔ _
    rw [← hf, (show Function.Injective f from f.injective).eq_iff, ← hcs, List.ofFn_injective.eq_iff,
      eq_comm, LinearEquiv.symm_apply_eq]
  · exact iff_of_false (fun hh => h hh.1) (fun he => h (by simp [he]))

theorem coord_exists_iff {θ z : ℂ} (hθ : IsAlgebraic ℚ θ) :
    (∃ cs, Coord θ z cs) ↔ z ∈ ℚ⟮θ⟯ := by
  refine ⟨by rintro ⟨_,h⟩; exact h.mem, fun hz => ?_⟩
  let p := adjoin.powerBasis hθ.isIntegral
  let x : ℚ⟮θ⟯ := ⟨z,hz⟩
  exact ⟨_, (coord_power_iff p ℚ⟮θ⟯.val x _).mpr rfl⟩

theorem primitive_exists {L : Type*} [Field L] [CharZero L] (E : IntermediateField ℚ L)
    [NumberField E] :
    ∃ θ : L, IsAlgebraic ℚ θ ∧ E = ℚ⟮θ⟯ := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ E
  refine ⟨x, (Algebra.IsAlgebraic.isAlgebraic x).algHom E.val, ?_⟩
  have he := lift_adjoin ℚ E {x}
  rw [Set.image_singleton] at he
  exact (lift_top ℚ E).symm.trans ((congrArg IntermediateField.lift hx.symm).trans he)

theorem nf_theta (θ : qbar) : NumberField ℚ⟮(θ : ℂ)⟯ := by
  have h : IsAlgebraic ℚ (θ : ℂ) := mem_algebraicClosure_iff.mp θ.prop
  have := adjoin.finiteDimensional h.isIntegral
  exact {}

theorem mem_theta_iff (θ : qbar) (g : GQ) :
    g ∈ GK ℚ⟮(θ : ℂ)⟯ ↔ g θ = θ := by
  let E := ℚ⟮(θ : ℂ)⟯
  have : NumberField E := nf_theta θ
  refine ⟨fun h => (mem_GK _).mp h θ (mem_adjoin_simple_self _ _), fun h => ?_⟩
  have he : g.toAlgHom.comp (inclQbar E) = inclQbar E := by
    apply (adjoin.powerBasis (show IsAlgebraic ℚ (θ : ℂ) from mem_algebraicClosure_iff.mp θ.prop).isIntegral).algHom_ext
    exact h
  exact (mem_GK_iff_incl E).mpr fun x => DFunLike.congr_fun he x

variable {K : IntermediateField ℚ ℂ} {A : Type*}
variable {f : GK K → A} {θ : qbar} {rows : Finset (qbar × A)}

theorem GalTable.normal_subgroup (h : GalTable K f θ rows) :
    (GKrel K ℚ⟮(θ : ℂ)⟯).Normal := by
  constructor
  intro σ hσ τ
  apply mem_GKrel.mpr
  apply (mem_theta_iff _ _).mpr
  change τ.val (σ.val ((τ⁻¹).val θ)) = θ
  rw [(mem_GK _).mp (mem_GKrel.mp hσ) _ (h.normal _)]
  exact AlgEquiv.apply_symm_apply _ _

theorem GalTable.row_mem (h : GalTable K f θ rows)
    {r : qbar × A} (hr : r ∈ rows) : (r.1 : ℂ) ∈ ℚ⟮(θ : ℂ)⟯ := by
  rw [← Finset.mem_coe, h.table] at hr
  obtain ⟨σ,rfl⟩ := hr
  exact h.normal σ

/-- A `GalTable` is an ordinary value table on the Galois group of
a finite extension. The restriction map is surjective, so all
automorphisms are represented, with no redundancy: label (first
column) is injective. -/
theorem GalTable.realizes [NumberField K] (h : GalTable K f θ rows) :
    let E := ℚ⟮(θ : ℂ)⟯
    letI : NumberField E := nf_theta θ
    letI : Algebra K E := incAlg h.le
    let gen : E := AdjoinSimple.gen ℚ (θ : ℂ)
    let label (g : Gal(E/K)) := inclQbar E (g gen)
    IsGalois K E ∧ Function.Injective label ∧
      ∃ r : GK K →* Gal(E/K), Continuous r ∧ Function.Surjective r ∧
        (∀ σ x, inclQbar E (r σ x) = σ.val (inclQbar E x)) ∧
        ∃ F : Gal(E/K) → A, (∀ σ, F (r σ) = f σ) ∧
          (rows : Set _) = Set.range fun g => (label g, F g) := by
  let E := ℚ⟮(θ : ℂ)⟯
  let : NumberField E := nf_theta θ
  let : Algebra K E := incAlg h.le
  let gen : E := AdjoinSimple.gen ℚ (θ : ℂ)
  let label (g : Gal(E/K)) := inclQbar E (g gen)
  have := h.normal_subgroup
  let r : GK K →* Gal(E/K) := restrictRel h.le
  have surj : Function.Surjective r := restrictRel_surjective h.le
  have lab (σ : GK K) : label (r σ) = σ.val θ := inclAlg_restrictRel h.le σ gen
  refine ⟨galoisRel h.le, ?_, r, continuous_restrictRel h.le, surj,
    inclAlg_restrictRel h.le, ?_⟩
  · intro g g' he
    have e : (g.restrictScalars ℚ).toAlgHom = (g'.restrictScalars ℚ).toAlgHom := by
      have ia : IsAlgebraic ℚ (θ : ℂ) := mem_algebraicClosure_iff.mp θ.prop
      apply (adjoin.powerBasis ia.isIntegral).algHom_ext
      exact inclQbar_injective E he
    exact AlgEquiv.ext fun x => DFunLike.congr_fun e x
  · choose a ha using (show Function.Surjective r from surj)
    let F (g : Gal(E/K)) := f (a g)
    have hF σ : F (r σ) = f σ := by
      apply h.factors
      rw [← lab, ha, lab]
    refine ⟨F, hF, ?_⟩
    rw [h.table]
    ext x
    constructor
    · rintro ⟨σ,rfl⟩
      exact ⟨r σ, Prod.ext (lab σ) (hF σ)⟩
    · rintro ⟨g,rfl⟩
      obtain ⟨σ,rfl⟩ := surj g
      exact ⟨σ, Prod.ext (lab σ).symm (hF σ).symm⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers
