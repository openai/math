module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.Harmonic
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormFil
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormCx

/-!
# Harmonic representatives and the Hodge filtration

For compact Kähler manifolds the inclusion from the filtered
complex induces an injection on cohomology, and its image is
complementary to that of the conjugate inclusion (in the
complementary degree). Here in a form combining both conclusions.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler.KForm

open Form Function

variable {X : Type*} [TopologicalSpace X] [Plots X] [CManifold X]
  [CompactSpace X] [T2Space X] (τ : KForm X)
  {i j k p q : ℤ} {α : Form X}

lemma cls_P (i) (hc : d α = 0) : cls i (τ.P α) = cls i α := by
  rw [eq_comm, ← sub_eq_zero, ← cls_sub i hc (τ.d_harmonic (τ.P_mem α)),
    ← τ.d_K_closed hc, cls_d]

def classIso (i : ℤ) : τ.harm i ≃ₗ[ℂ] (cx X).H i :=
  LinearEquiv.ofBijective
    { toFun x := cls i x.val
      map_add' x y := cls_add _ (τ.harm_closed x) (τ.harm_closed y)
      map_smul' c x := cls_smul _ c (τ.harm_closed x) }
    (by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro x hx
        obtain ⟨β,he⟩ := (cls_eq_zero' (τ.harm_deg x) (τ.harm_closed x)).mp hx
        apply Subtype.ext
        rw [← τ.P_self (τ.harm_mem x), ← he, τ.P_d]
        rfl
      · intro y
        obtain ⟨a,ha,hc,rfl⟩ := cls_surj y
        exact ⟨⟨τ.P a, τ.mem_harm.mpr ⟨τ.P_deg ha, τ.P_mem _⟩⟩, τ.cls_P i hc⟩)

lemma classIso_apply (x : τ.harm i) :
    τ.classIso i x = cls i x.val := by rfl

lemma classIso_real (x : τ.harm i) :
    τ.classIso i (τ.realH x) = barCx.H i (τ.classIso i x) :=
  (barCx_cls i (τ.harm_closed x)).symm

lemma classIso_cup :
    τ.cup.Maps ((Form.cup X).cupOp cup_bilinear) (fun i => τ.classIso i) := by
  intro i j k h x y
  dsimp only
  rw [classIso_apply, cup_val, classIso_apply, classIso_apply, Cx.Pairing.cupOp_cup,
    cup_cls _ (τ.harm_deg x) (τ.harm_closed x) (τ.harm_closed y)]
  exact τ.cls_P _ (by rw [d_mul, τ.harm_closed x, τ.harm_closed y, zero_mul, mul_zero, zero_add])

lemma classIso_symm_cls (ha : α.HasDeg i) (hc : d α = 0) :
    ((τ.classIso i).symm (cls i α)).val = τ.P α := by
  let x : τ.harm i := ⟨τ.P α, τ.mem_harm.mpr ⟨τ.P_deg ha, τ.P_mem _⟩⟩
  rw [← τ.cls_P i hc, show cls i (τ.P α) = τ.classIso i x by rfl, LinearEquiv.symm_apply_apply]

lemma P_fil (ha : α.IsFil p) : (τ.P α).IsFil p :=
  isFil_iff_hproj.mpr fun _ hi => by rw [← τ.P_hproj, ha.hproj_eq_zero hi, map_zero]

lemma K_fil (ha : α.IsFil p) : (τ.K α).IsFil p :=
  isFil_iff_hproj.mpr fun _ hi => by rw [← τ.K_hproj, ha.hproj_eq_zero hi, map_zero]

omit [T2Space X] in
lemma weilH_of_type (x : τ.harm i) (hx : x.val.HasType p q) :
    τ.weilH x = Complex.I ^ (p-q) • x := by
  apply Subtype.ext
  rw [τ.weilH_val, weilForm_eq, hx.weil_eq]
  rfl

omit [T2Space X] in
@[elab_as_elim] lemma induction_type {M : τ.harm i → Prop} (x : τ.harm i)
    (type : ∀ (x : τ.harm i) (p q : ℤ), p + q = i → x.val.HasType p q → M x)
    (add : ∀ x y, M x → M y → M (x+y)) :
    M x := by
  let y (p : ℤ) : τ.harm i := ⟨hproj p x.val, τ.mem_harm.mpr
    ⟨(τ.harm_deg x).hproj p, τ.harmonic_hproj p (τ.harm_mem x)⟩⟩
  have h : ∑ p ∈ Finset.Icc 0 i, y p = x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact (τ.harm_deg x).sum_hproj
  rw [← h]
  exact Finset.sum_induction y M add (type 0 0 i (zero_add i) (hasType_zero ..))
    (fun p _ => type _ p (i-p) (by omega) ((τ.harm_deg x).type_hproj p))

/-- Identify a complex with the filtered smooth forms. -/
structure RealizesFil {A : Cx} (f : A ⟶ₖ cx X) (p : ℤ) : Prop where
  inj (i : ℤ) : Injective (f.f i)
  range {i : ℤ} (x) : x ∈ Set.range (f.f i) ↔ (val x).IsFil p

variable {A B : Cx} {f : A ⟶ₖ cx X} {g : B ⟶ₖ cx X}

include τ in
lemma strict (hf : RealizesFil f p) (i) : Injective (f.H i) := by
  rw [Cx.Hom.H_inj_iff]
  intro x hx hd
  have ha := hasDeg_val (f.f i x)
  have hk := (τ.K_deg ha).val_term
  obtain ⟨y,he⟩ := (hf.range (term (i-1) (τ.K (val (f.f i x))))).mpr (by
    rw [hk]
    exact τ.K_fil ((hf.range _).mp ⟨_,rfl⟩))
  refine ⟨y, hf.inj i (val_injective ?_)⟩
  rw [← f.comm, val_d, he, hk, τ.d_K_closed ((cycle_iff _).mp (hx.map _))]
  obtain ⟨a,ea⟩ := (bdry_iff' _).mp hd
  rw [← ea, τ.P_d, sub_zero]

lemma image (hf : RealizesFil f p) (x : τ.harm i) :
    τ.classIso i x ∈ Set.range (f.H i) ↔ x.val.IsFil p := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨a,ha,rfl⟩ := Cx.cl_surj y
    rw [f.H_cl ha, ← cls_val] at hy
    rw [← (τ.classIso i).symm_apply_apply x, ← hy,
      τ.classIso_symm_cls (hasDeg_val _) ((cycle_iff _).mp (ha.map _))]
    exact τ.P_fil ((hf.range _).mp ⟨_,rfl⟩)
  · intro h
    obtain ⟨a,he⟩ := (hf.range (term i x.val)).mpr (by rw [(τ.harm_deg x).val_term]; exact h)
    have hc : A.Cycle a := by
      unfold Cx.Cycle
      apply hf.inj _
      rw [map_zero, ← f.comm, he]
      exact cycle_term _ (τ.harm_closed x)
    exact ⟨A.cl a, by rw [f.H_cl hc, he]; rfl⟩

omit [T2Space X] in
private lemma disjoint (h : i < p + q) (x y : τ.harm i)
    (hx : x.val.IsFil p) (hy : y.val.IsFil q)
    (he : x + τ.realH y = 0) : x = 0 ∧ y = 0 := by
  have e : x.val + bar y.val = 0 := congrArg Subtype.val he
  have hx0 : x.val = 0 := by
    refine ext_hproj fun j => ?_
    rw [map_zero]
    by_cases hj : j < p
    · exact hx.hproj_eq_zero hj
    have e' := congrArg (biproj j (i-j)) e
    rwa [map_add, map_zero, biproj_bar, biproj_apply, biproj_apply,
      add_sub_cancel j i, (τ.harm_deg x).proj_self, sub_add_cancel i j,
      (τ.harm_deg y).proj_self, hy.hproj_eq_zero (by omega), map_zero, add_zero] at e'
  rw [hx0, zero_add] at e
  exact ⟨Subtype.ext hx0, Subtype.ext (by rw [← bar_bar y.val, e, map_zero]; rfl)⟩

include τ in
theorem purity (hf : RealizesFil f p) (hg : RealizesFil g q) (h : p + q = i + 1) :
    Bijective (fun z : A.H i × B.H i => f.H i z.1 + barCx.H i (g.H i z.2)) := by
  let μ := (f.H i).coprod ((barCx.H i).comp (g.H i))
  change Bijective μ
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a,b⟩ (e : f.H i a + barCx.H i (g.H i b) = 0)
    obtain ⟨x,hx⟩ := (τ.classIso i).surjective (f.H i a)
    obtain ⟨y,hy⟩ := (τ.classIso i).surjective (g.H i b)
    obtain ⟨rfl,rfl⟩ := τ.disjoint (p := p) (q := q) (by omega) x y
      ((τ.image hf x).mp ⟨_,hx.symm⟩) ((τ.image hg y).mp ⟨_,hy.symm⟩)
      ((τ.classIso i).injective (by rw [map_add, map_zero, τ.classIso_real, hx, hy, e]))
    exact Prod.ext ((τ.strict hf i) (by simp [← hx])) ((τ.strict hg i) (by simp [← hy]))
  · intro z
    obtain ⟨x,rfl⟩ := (τ.classIso i).surjective z
    change τ.classIso i x ∈ μ.range
    induction x using induction_type with
    | type x r s he hx =>
      by_cases hr : p ≤ r
      · obtain ⟨a,ha⟩ := (τ.image hf x).mpr (hx.isFil.mono hr)
        exact ⟨(a,0), by simp [μ, ha]⟩
      obtain ⟨b,hb⟩ := (τ.image hg (τ.realH x)).mpr (hx.bar.isFil.mono (by omega))
      exact ⟨(0,b), by simp [μ, hb, ← τ.classIso_real,
        show τ.realH (τ.realH x) = x from Subtype.ext (bar_bar _)]⟩
    | add _ _ x y => rw [map_add]; exact add_mem x y

end OAI.NumberTheory.Transcendence.Analytic.Kahler.KForm
