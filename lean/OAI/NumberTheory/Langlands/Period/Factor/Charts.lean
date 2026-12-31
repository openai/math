module
public import OAI.NumberTheory.Langlands.Period.Factor.Transport
public import OAI.NumberTheory.Langlands.FRep.PeriodBasic
public import OAI.NumberTheory.Langlands.MonodromyAPI
public import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Calibrating periods against the comparison frames
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Period.Factor

open scoped TensorProduct
open Function Module Filter Topology


open LocalWD

variable {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (h : (resChar K).val = p)
variable [PeriodRings] [PeriodRingFacts]
variable (X : FRep (QpBar p) (AbsGal K))

/-- Explicitly compare each realizing WD map against its comparison frame.
At ε-specialization the frame identifies WD coordinates of periods with the periods. -/
theorem chart [LocalWDData] {r : Rigid h}
    (s : (P.comparison _ r).Frame X X.localWD) :
    ∃ t : Space X →ₗ[QpBar p] X.localWD.r, ∀ H, Realizes h X H 1 t ∧
      ∀ x ∈ D h X H, (s.Y.map (P.eps p)).mulVec
        (algebraMap _ _ ∘ s.c.equivFun (t x)) = P.eps p ∘ PT.coords s.b x := by
  refine ⟨transport s 1, fun H => ⟨realizes H s 1, fun x hx => ?_⟩⟩
  rw [← read s,eval_vec]
  refine congrArg _ (funext fun i => ?_)
  rw [comp_apply,comp_apply,formula,val_smooth h r 1 (smooth_column H s hx i),eval_one]

lemma gen (H : OpenSubgroup (AbsGal K))
    {U V : FRep (QpBar p) (↥H.toSubgroup)}
    (u : U.Admissible (BSt.rep (gal h H))) (v : U.TensorGenerated V) :
    V.Admissible (BSt.rep (gal h H)) := by
  have reg := BSt.regular (open_range h H)
  have := finite_base h H
  induction v with
  | self => exact u
  | one => exact FRep.admissible_of_trivial (fun _ _ => rfl) reg.one
  | prod _ _ i j => exact i.prod j
  | tensor _ _ i j => exact i.tensor j (BSt.action _)
  | dual _ i => exact i.dual reg
  | sub _ e i =>
    obtain ⟨f,f'⟩ := e
    exact i.of_injective reg f f'

/-- One finite Galois extension works for all tensor-generated, and higher too. -/
theorem uniform [PeriodMonodromy] (hx : X.LocalGeometric) (r : Rigid h)
    (H : OpenSubgroup (AbsGal K)) :
    ∃ J : OpenSubgroup (AbsGal K), J ≤ H ∧ J.toSubgroup.Normal ∧
      ∀ H' ≤ J, ∀ Y, X.TensorGenerated Y → Expected h Y H' := by
  obtain ⟨U,u,a⟩ := (hx.dRAdmissible h).potSt (openEmbedding h).isOpen_range
    (openEmbedding h).continuous
  let V : OpenSubgroup (AbsGal K) := ⟨U,u⟩
  let B := H ⊓ V
  obtain ⟨J,j⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    ⟨B.isClosed,B.isOpen⟩ B.one_mem
  have le : J.toOpenSubgroup ≤ H ⊓ V := j
  refine ⟨J.toOpenSubgroup,(le_inf_iff.mp le).1,inferInstance,?_⟩
  intro H' h' Y hy
  have le' : H'.toSubgroup ≤ U := show H' ≤ V from h'.trans (le_inf_iff.mp le).2
  exact (factors h Y H' r).expected
    (gen h H' (FRep.Admissible.comp a (Subgroup.inclusion le'))
      (hy.comp H'.toSubgroup.subtype))

/-! ## Going between factors by Frobenius -/

variable (H : OpenSubgroup (AbsGal K))

lemma base_frob :
    ∃ f : base h H ≃ₐ[ℚ_[p]] base h H,
      (∀ c, BSt.phi p (BSt.base (gal h H) c) = BSt.base (gal h H) (f c)) ∧
      IntermediateField.fixedField (Subgroup.zpowers f) = ⊥ := by
  have := finite_base h H
  let i := BCris.base (gal h H)
  have reg := BCris.regular (open_range h H)
  let e := AlgEquiv.ofBijective i.rangeRestrict ⟨i.rangeRestrict.injective,i.rangeRestrict_surjective⟩
  let a := ((BCris.phi p).toAlgHom.comp i).codRestrict i.range (by
    intro x
    refine reg.const (fun g => ?_)
    change gal h H g • BCris.phi p (i x) = _
    rw [BCris.smul_phi]
    exact congrArg _ (reg.fixed x g))
  let u := e.symm.toAlgHom.comp a
  let f := AlgEquiv.ofBijective u ⟨u.injective,
    u.toLinearMap.injective_iff_surjective.mp u.injective⟩
  have eq (x) : BCris.phi p (i x) = i (f x) :=
    congrArg Subtype.val (e.apply_symm_apply (a x)).symm
  refine ⟨f, fun x => ?_, bot_unique ?_⟩
  · exact (BSt.phi_cris (i x)).trans (congrArg _ (eq x))
  · intro x hx
    obtain ⟨c,hc⟩ := BCris.constants (i x)
      (by rw [eq, (IntermediateField.mem_fixedField_iff _ _).mp hx f (Subgroup.mem_zpowers f)])
      (by rw [BCris.map_base]; exact ⟨_, (IsScalarTower.algebraMap_apply ..).symm⟩)
    exact ⟨c,i.injective ((i.commutes c).trans hc)⟩

omit [PeriodRings] [PeriodRingFacts] in
lemma rotate (f : base h H ≃ₐ[ℚ_[p]] base h H)
    (fix : IntermediateField.fixedField (Subgroup.zpowers f) = ⊥)
    (τ υ : base h H →ₐ[ℚ_[p]] QpBar p) :
    ∃ n : ℕ, ∀ x, υ ((f ^ n) x) = τ x := by
  classical
  have := finite_base h H
  let j (g : Subgroup.zpowers f) := υ.comp g.1.toAlgHom
  have bij : Bijective j := by
    rw [Fintype.bijective_iff_injective_and_card, AlgHom.card,
      ← Nat.card_eq_fintype_card, ← IntermediateField.finrank_fixedField_eq_card, fix,
      IntermediateField.finrank_bot']
    exact ⟨fun g k e => Subtype.ext (AlgEquiv.ext fun x =>
      υ.injective (DFunLike.congr_fun e x)),rfl⟩
  obtain ⟨⟨g,hg⟩,rfl⟩ := bij.surjective τ
  obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr hg
  exact ⟨n,fun _ => rfl⟩

abbrev act (c : base h H) : Space X →ₗ[QpBar p] Space X :=
  PT.rmul _ _ _ (BSt.base (gal h H) c)

lemma F_smul (f : base h H ≃ₐ[ℚ_[p]] base h H)
    (hf : ∀ c, BSt.phi p (BSt.base (gal h H) c) = BSt.base (gal h H) (f c))
    (n : ℕ) (c x) :
    (F X ^ n) (act h X H c x) = act h X H ((f ^ n) c) ((F X ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih, AlgEquiv.mul_apply]
    generalize ((f ^ n) c) = d
    generalize ((F X ^ n) x) = y
    change PT.stPhi p _ _ (act h X H d y) = act h X H _ (PT.stPhi p _ _ y)
    induction y using PT.induction_on with
    | zero => simp
    | add _ _ h k => simp only [map_add,h,k]
    | tmul => simp only [act,PT.rmul_tmul,PT.stPhi_tmul,map_mul,hf]

lemma W_F (w) (n : ℕ) (x) :
    W h X w ((F X ^ n) x) = (F X ^ n) (W h X w x) := by
  have s (g y) : descent h X g (F X y) = F X (descent h X g y) :=
    FRep.diag_map (Representation.IntertwiningMap.id X.ρ)
      (BSt.phi p).toLinearEquiv.toLinearMap g (fun a => (BSt.smul_phi _ _).symm) y
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',LinearEquiv.mul_apply,LinearEquiv.mul_apply,← ih,W,
      ← LinearEquiv.mul_apply,← ((Commute.refl (F X)).zpow_right _).eq,LinearEquiv.mul_apply,s]
    rfl

omit [LocalFld K] [IsUltrametricDist K] in
lemma N_F (n : ℕ) (x) : N X ((F X ^ n) x) = p ^ n • (F X ^ n) (N X x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq (y) : N X (F X y) = p • F X (N X y) := PT.stMon_stPhi y
    rw [pow_succ',pow_succ',LinearEquiv.mul_apply,eq,ih,map_nsmul,mul_smul,LinearEquiv.mul_apply]

/-- Every coefficient factor transports to any other by a nonnegative power of F,
uniformly in X, commuting with W and scaling N. -/
theorem coefficient (τ υ : base h H →ₐ[ℚ_[p]] QpBar p) :
    ∃ n : ℕ, ∃ g : base h H ≃ₐ[ℚ_[p]] base h H, (∀ c, υ (g c) = τ c) ∧
    ∀ X x, ((F X ^ n) x ∈ fiber h X H υ ↔ x ∈ fiber h X H τ) ∧
      (∀ c, (F X ^ n) (act h X H c x) = act h X H (g c) ((F X ^ n) x)) ∧
      (∀ w, W h X w ((F X ^ n) x) = (F X ^ n) (W h X w x)) ∧
      N X ((F X ^ n) x) = p ^ n • (F X ^ n) (N X x) := by
  obtain ⟨f,hf,fix⟩ := base_frob h H
  obtain ⟨n,hn⟩ := rotate h H f fix τ υ
  refine ⟨n,f ^ n,hn,fun X x => ⟨?_, fun c => F_smul h X H f hf n c x,
    fun w => W_F h X w _ _, N_F ..⟩⟩
  let e := F X ^ n
  suffices (∀ c, act h X H c (e x) = υ c • e x) ↔ ∀ c, act h X H c x = τ c • x by
    have hm : e x ∈ D h X H ↔ x ∈ D h X H := by simpa using Fn_mem h X H x (n:ℤ)
    exact and_congr hm this
  rw [(f ^ n).surjective.forall]
  refine forall_congr' (fun c => ?_)
  unfold e
  rw [← F_smul h X H f hf,hn,← map_smul]
  exact e.injective.eq_iff

abbrev Semi : Prop := (X.comp H.toSubgroup.subtype).StAdmissible (gal h H)


/-! ## Uniformity at any extension semistabilizing one object -/

omit [PeriodRingFacts] [PeriodRings] in
lemma no_room {k E G R L M : Type} [Field k] [Field E] [Algebra k E]
    [Group G] [CommRing R] [Algebra k R] [Field L] [Algebra k L]
    [Field M] [Algebra k M] [FiniteDimensional k M]
    (Y : FRep E G) (σ : Representation k G R)
    (i : L →ₐ[k] M) (d : M →ₐ[k] R) (reg : RegularAction σ (d.comp i))
    (W : Submodule E (PT k E Y R))
    (stable : ∀ c x, x ∈ Y.periods σ → PT.rmul k E Y (d c) x ∈ W)
    [FiniteDimensional E (Y.periods σ)] [FiniteDimensional E W]
    (e : finrank E (Y.periods σ) = finrank k L * Y.dim)
    (e' : finrank E W = finrank k M * Y.dim) :
    ∀ x ∈ W, x ∈ Y.periodSpan σ := by
  have := reg.domain
  let c := d.comp i
  let := i.toAlgebra
  let := c.toAlgebra
  have : IsScalarTower k L M :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x => (i.commutes x).symm)
  have : IsScalarTower k L R :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x => (c.commutes x).symm)
  have := FiniteDimensional.right k L M
  let I := Fin (finrank L M)
  let b := finBasis L M
  let act a := PT.rmul k E Y (d a)
  let v : M →ₐ[L] R := ⟨d.toRingHom,fun _ => rfl⟩
  replace reg : RegularAction σ (IsScalarTower.toAlgHom k L R) := reg
  obtain ⟨w,hw⟩ := v.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr v.injective)
  let f : (I → Y.periods σ) →ₗ[E] PT k E Y R :=
    ∑ t, (act (b t)).comp ((Y.periods σ).subtype.comp (LinearMap.proj t))
  have ff (z) : f z = ∑ t, act (b t) (z t) := LinearMap.sum_apply ..
  let g := f.codRestrict W (by
    intro z; rw [ff]
    exact W.sum_mem (fun t _ => stable _ _ (z t).property))
  have ig : Injective g := by
    refine (injective_iff_map_eq_zero _).mpr fun z hz => funext fun t => Subtype.ext ?_
    have hx : f z = 0 := congrArg Subtype.val hz
    let L' := (b.coord t).comp w
    have he (s) : reg.operator Y L' (act (b s) (z s)) =
        if s = t then (z t).val else 0 := by
      change reg.operator Y L' (PT.rmul _ _ _ (v (b s)) _) = _
      rw [reg.operator_apply Y L' (z s).property]
      simp [L', show w (v (b s)) = _ from DFunLike.congr_fun hw _,Basis.repr_self]
      by_cases hs : s = t <;> simp [hs,PT.rmul_one,PT.rmul_zero]
    have eq := congrArg (reg.operator Y L') hx
    rw [ff,map_sum,map_zero] at eq
    simp only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at eq
    exact eq
  have sg : Surjective g := by
    refine (g.injective_iff_surjective_of_finrank_eq_finrank ?_).mp ig
    rw [finrank_pi_fintype,e,e']
    simp only [Finset.sum_const,Finset.card_univ,I,Fintype.card_fin,smul_eq_mul]
    rw [← mul_assoc,mul_comm (finrank _ _),finrank_mul_finrank]
  intro x hx
  obtain ⟨z,hz⟩ := sg ⟨x,hx⟩
  rw [← show f z = x from congrArg Subtype.val hz,ff]
  exact Submodule.sum_mem (Y.periodSpan _) (fun t _ =>
    FRep.periodSpan_rmul _ (FRep.mem_periodSpan (z t).property))

lemma saturated (r : Rigid h) (e : Expected h X H)
    (J : OpenSubgroup (AbsGal K)) (j : J ≤ H) (a : Semi h X J) :
    Semi h X H := by
  -- Compare columns for H and J; constants basis independent by regularity.
  have := finite_base h H
  have := finite_base h J
  have := finite h X H
  have := finite h X J
  have le : base h H ≤ base h J := by
    rintro x ⟨hx,u⟩
    refine ⟨?_,u⟩
    change x ∈ fixedBase _ at hx ⊢
    rw [fixedBase,IntermediateField.mem_fixedField_iff] at *
    rintro g ⟨s,rfl⟩
    exact hx _ ⟨⟨s,j s.property⟩, rfl⟩
  let Y := X.comp H.toSubgroup.subtype
  have rj := BSt.regular (open_range h J)
  suffices (X.comp J.toSubgroup.subtype).periodSpan (BSt.rep (gal h J)) ≤
      Y.periodSpan (BSt.rep (gal h H)) from top_unique (a.ge.trans this)
  refine Submodule.span_le.mpr (fun x hx => ?_)
  have : FiniteDimensional (QpBar p) (Y.periods (BSt.rep (gal h H))) := finite h X H
  refine no_room Y _ (IntermediateField.inclusion le) (BSt.base (gal h J))
    (BSt.regular (open_range h H)) (D h X J) ?_ e ((factors h X J r).expected a) x hx
  exact fun c v hv => rj.rmul_mem_periods _ (rj.fixed c)
    ((mem_D ..).mpr fun s hs => (mem_D ..).mp hv s (j hs))

/-- For any semistabilizing field in period dimension sense. -/
theorem all_generated [PeriodMonodromy] (hx : X.LocalGeometric) (r : Rigid h)
    (e : Expected h X H) (Y) (hy : X.TensorGenerated Y) : Expected h Y H := by
  obtain ⟨U,u,a⟩ := (hx.dRAdmissible h).potSt (openEmbedding h).isOpen_range
    (openEmbedding h).continuous
  let J := H ⊓ (⟨U,u⟩ : OpenSubgroup _)
  have toU : J.toSubgroup ≤ U := show J ≤ ⟨U,u⟩ from inf_le_right
  have sx := saturated h X H r e J inf_le_left
    (FRep.Admissible.comp a (Subgroup.inclusion toU))
  exact (factors h Y H r).expected (gen h H sx (hy.comp _))
