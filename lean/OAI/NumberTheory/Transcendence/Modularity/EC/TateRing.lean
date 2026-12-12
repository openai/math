module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveGalois
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Arithmetic expansion ring for level n

For the Tate equation. We use level q-expansions in the earlier
development on modular curves (`MixedTate.Elliptic.MCurve`).

Inside complex Laurent series indexed by s, q = sⁿ, we take

   D = ℤ((q))[ℚ,ζ,s]

and show it contains the torsion-coordinate series. We study
specializations of this ring extending given maps on ℤ[[q]].
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC.TateCurve.Level

open LaurentSeries
open MixedTate.Elliptic MCurve


/-! ### Base localization -/

open PowerSeries (X)

abbrev Ps := PowerSeries ℤ
abbrev Ls := ℤ⸨X⸩
abbrev Cf := ℂ⸨X⸩

private abbrev M : Submonoid Ls := (nonZeroDivisors ℤ).map (algebraMap ℤ Ls)

private abbrev Loc := Localization M

variable {K : Type} [Field K] [CharZero K]

variable (n : ℕ) [NeZero n]

def base : Ls →+* Cf :=
  (expand ⟨n,NeZero.pos n⟩).toRingHom.comp (mapHom (algebraMap ℤ ℂ))

def root : ℂ := ZMod.stdAddChar (1 : ZMod n)
def z : Cf := HahnSeries.C (root n)
def s : Cf := HahnSeries.single 1 1

def D : Subalgebra ℚ Cf :=
  Algebra.adjoin ℚ (insert (z n) (insert s (Set.range (base n))))


def Z : D n := ⟨_,Algebra.subset_adjoin (.inl rfl)⟩
def S : D n := ⟨_,Algebra.subset_adjoin (.inr (.inl rfl))⟩
def baseD : Ls →+* D n :=
  (base n).codRestrict _ (fun a => Algebra.subset_adjoin (.inr (.inr ⟨a,rfl⟩)))

def raw : Ps →+* D n := (baseD n).comp (algebraMap Ps Ls)

lemma Z_pow : Z n ^ n = 1 := by
  apply Subtype.ext
  change HahnSeries.C _ ^ _ = 1
  rw [← map_pow,root,char_pow,map_one]

lemma S_pow : S n ^ n = raw n X := by
  apply Subtype.ext
  let e : ℕ+ := ⟨n, NeZero.pos n⟩
  change s ^ n = expand e (mapHom (algebraMap ℤ ℂ) (HahnSeries.ofPowerSeries ℤ ℤ X))
  rw [HahnSeries.ofPowerSeries_X, mapHom_single, map_one]
  calc
    _ = (HahnSeries.single (n : ℤ)) (1 : ℂ) := by simp [s, HahnSeries.single_pow]
    _ = _ := by
      change (HahnSeries.single (e : ℤ) (1 : ℂ) : Cf) = _
      simpa only [mul_one] using (expand_single e (1 : ℤ) (1 : ℂ)).symm

lemma raw_unit : IsUnit (raw n X) :=
  ((IsLocalization.Away.algebraMap_isUnit (S:=Ls) X).map (baseD n))

@[elab_as_elim]
lemma D_induction {P : D n → Prop} (Z : P (Z n)) (S : P (S n))
    (base : ∀ a, P (baseD n a)) (rat : ∀ a, P (algebraMap ℚ _ a))
    (add : ∀ a b, P a → P b → P (a+b))
    (mul : ∀ a b, P a → P b → P (a*b))
    (x : D n) : P x := by
  rcases x with ⟨x,h⟩
  induction h using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with rfl|rfl|⟨a,rfl⟩
    exact Z
    exact S
    exact base a
  | algebraMap a => exact rat a
  | add a b hx hy ha hb => exact add ⟨a,hx⟩ ⟨b,hy⟩ ha hb
  | mul a b hx hy ha hb => exact mul ⟨a,hx⟩ ⟨b,hy⟩ ha hb

lemma D_ext {R : Type} [CommRing R] (f g : D n →+* R)
    (hz : f (Z n) = g (Z n)) (hs : f (S n) = g (S n))
    (hb : f.comp (raw n) = g.comp (raw n)) : f = g := by
  have be : f.comp (baseD n) = g.comp (baseD n) :=
    IsLocalization.ringHom_ext (Submonoid.powers (X : Ps)) hb
  have qe : f.comp (algebraMap ℚ _) = g.comp (algebraMap ℚ _) :=
    Subsingleton.elim ..
  apply RingHom.ext; intro x
  induction x using D_induction with
  | Z => exact hz
  | S => exact hs
  | base a => exact DFunLike.congr_fun be a
  | rat a => exact DFunLike.congr_fun qe a
  | add _ _ ha hb => simp [ha,hb]
  | mul _ _ ha hb => simp [ha,hb]

/-! ### Extension of maps -/

omit [CharZero K] in
private lemma extend_integral {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    [Algebra.IsIntegral R T] (h : Function.Injective (algebraMap R T)) [IsAlgClosed K]
    (i : R →+* K) :
    ∃ j : T →+* K, j.comp (algebraMap R T) = i := by
  have := RingHom.ker_isPrime i
  obtain ⟨P,-,_,hP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker i)
    (⊥ : Ideal T) (by change Ideal.comap (algebraMap R T) ⊥ ≤ _
                      rw [Ideal.comap_bot_of_injective _ h]
                      exact bot_le)
  have : P.LiesOver (RingHom.ker i) := ⟨hP.symm⟩
  let := (RingHom.kerLift i).toAlgebra
  have inj : Function.Injective (algebraMap (R ⧸ RingHom.ker i) K) := RingHom.kerLift_injective i
  have : Module.IsTorsionFree (R ⧸ RingHom.ker i) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  let g : T ⧸ P →ₐ[R ⧸ RingHom.ker i] K := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk P),
    RingHom.ext fun x => g.commutes (Ideal.Quotient.mk _ x)⟩

private def extend {T : Type} [CommRing T] [Algebra ℚ T] (i : Ls →+* T) : Loc →+* T :=
  IsLocalization.lift (g := i) (fun y : M => by
    rcases y with ⟨_,m,hm,rfl⟩
    have hu : IsUnit (m : ℚ) := by simpa using (show m ≠ 0 from nonZeroDivisors.ne_zero hm)
    simpa using hu.map (algebraMap ℚ T))

private def ltD : Loc →+* D n := extend (baseD n)


private def qToLoc : ℚ →+* Loc :=
  IsLocalization.lift (g := (algebraMap Ls Loc).comp (algebraMap ℤ Ls))
    (fun y : nonZeroDivisors ℤ => IsLocalization.map_units Loc
      (⟨_, y.val,y.property,rfl⟩ : M))

lemma over_any [IsAlgClosed K] (i : Ps →+* K) (hi : IsUnit (i X)) :
    ∃ j : D n →+* K, j.comp (raw n) = i := by
  let := (ltD n).toAlgebra
  have e (a) : algebraMap Loc (D n) (algebraMap Ls Loc a) = baseD n a :=
    IsLocalization.lift_eq _ a
  have h : Function.Injective (algebraMap Loc (D n)) := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq M]
    intro a b; refine ⟨congrArg _,fun h => ?_⟩
    rw [e,e] at h
    have : a = b := mapHom_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)
      (expand_injective ⟨n,NeZero.pos n⟩ (congrArg Subtype.val h))
    rw [this]
  have hint (a) : IsIntegral Loc (baseD n a) := by rw [← e]; exact isIntegral_algebraMap
  have qs : (algebraMap Loc (D n)).comp qToLoc = algebraMap ℚ _ := Subsingleton.elim ..
  have : Algebra.IsIntegral Loc (D n) := by
    constructor; intro x
    induction x using D_induction with
    | Z => exact .of_pow (NeZero.pos n) (by rw [Z_pow]; exact isIntegral_one)
    | S => exact .of_pow (NeZero.pos n) (by rw [S_pow]; exact hint _)
    | base => exact hint _
    | rat => rw [← qs]; exact isIntegral_algebraMap
    | add _ _ ha hb => exact ha.add hb
    | mul _ _ ha hb => exact ha.mul hb
  obtain ⟨j,hj⟩ := extend_integral h (extend (IsLocalization.Away.lift _ hi))
  refine ⟨j, RingHom.ext fun a => ?_⟩
  rw [raw,RingHom.comp_apply,RingHom.comp_apply,← e,← RingHom.comp_apply,hj,
    extend,IsLocalization.lift_eq,IsLocalization.Away.lift_eq]

lemma primitive : IsPrimitiveRoot (root n) n := char_primitive n

open Polynomial in
lemma primitive_Z (j : D n →+* K) : IsPrimitiveRoot (j (Z n)) n := by
  rw [← isRoot_cyclotomic_iff, ← map_cyclotomic n j]
  apply Polynomial.IsRoot.map
  rw [isRoot_cyclotomic_iff]
  exact .of_map_of_injective
    ((primitive n).map_of_injective (f := HahnSeries.C) HahnSeries.C.injective)
    (f := (D n).val) Subtype.val_injective

open IntermediateField Polynomial in
lemma root_auto (a : ℕ) (h : a.Coprime n) :
    ∃ σ : ℂ ≃+* ℂ, σ (root n) = root n ^ a := by
  have hi : IsIntegral ℚ (root n) :=
    .of_pow (NeZero.pos n) (by rw [(primitive n).pow_eq_one]; exact isIntegral_one)
  have hm : root n ^ a ∈ (minpoly ℚ (root n)).aroots ℂ := by
    rw [mem_aroots,and_iff_right (minpoly.ne_zero hi),
      ← cyclotomic_eq_minpoly_rat (primitive n) (NeZero.pos n),
      cyclotomic_eq_minpoly_rat ((primitive n).pow_of_coprime a h) (NeZero.pos n),minpoly.aeval]
  obtain ⟨σ,hσ⟩ := Fields.exists_extend_adjoin (Set.finite_singleton _)
    ((algHomAdjoinIntegralEquiv ℚ hi).symm ⟨_,hm⟩)
  exact ⟨σ.toRingEquiv,(hσ (AdjoinSimple.gen _ _)).trans
    (algHomAdjoinIntegralEquiv_symm_apply_gen ..)⟩


/-! ### Rotation and coefficient transformations -/

def rootU : ℂˣ := ((primitive n).isUnit (NeZero.ne n)).unit

variable (σ : ℂ ≃+* ℂ) (a c : ℕ)

def transform : Cf →+* Cf :=
  (rescale (rootU n ^ c)).toRingHom.comp (auto σ)

lemma transform_z (ha : σ (root n) = root n ^ a) :
    transform n σ c (z n) = z n ^ a := by
  simp [transform,auto,z,ha]

lemma transform_s : transform n σ c s = z n ^ c * s := by
  simp only [transform,auto,s,z,RingHom.comp_apply,mapHom_single,map_one,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,rescale_single,zpow_one,Units.val_pow_eq_pow_val,← map_pow]
  simp [rootU,HahnSeries.C_apply,HahnSeries.single_mul_single]

lemma transform_base (b) : transform n σ c (base n b) = base n b := by
  have e : (rootU n ^ c) ^ n = 1 :=
    Units.ext (by rw [pow_right_comm]; simp [rootU,(primitive n).pow_eq_one])
  unfold transform auto base
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  erw [mapHom_expand, ← mapHom_comp, rescale_expand]
  rw [show ((σ : ℂ →+* ℂ).comp (algebraMap ℤ ℂ)) = algebraMap ℤ ℂ from Subsingleton.elim ..]
  change expand _ (rescale ((rootU n ^ c) ^ n) _) = _
  rw [e,rescale_one]


lemma D_shift (ha : σ (root n) = root n ^ a) :
    ∃ f : D n →+* D n,
      f (Z n) = Z n ^ a ∧ f (S n) = Z n ^ c * S n ∧
      f.comp (raw n) = raw n ∧
      ∀ x, (f x).val = transform n σ c x.val := by
  let g := (transform n σ c).comp (D n).val.toRingHom
  have hz : g (Z n) = (Z n ^ a).val := transform_z n σ a c ha
  have hs : g (S n) = (Z n ^ c * S n).val := transform_s ..
  have hb (b) : g (baseD n b) = (baseD n b).val := transform_base ..
  have hg (x) : g x ∈ D n := by
    induction x using D_induction with
    | Z => rw [hz]; exact Subtype.property _
    | S => rw [hs]; exact Subtype.property _
    | base => rw [hb]; exact Subtype.property _
    | rat a =>
      rw [← RingHom.comp_apply, show g.comp (algebraMap ℚ _) = algebraMap ℚ _ from Subsingleton.elim ..]
      exact (D n).algebraMap_mem a
    | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  exact ⟨g.codRestrict _ hg,Subtype.ext hz,Subtype.ext hs,RingHom.ext fun _ =>
    Subtype.ext (hb _),fun _ => rfl⟩

lemma specialize [IsAlgClosed K] (i : Ps →+* K) (hi : IsUnit (i X))
    {ζ r : K} (hz : IsPrimitiveRoot ζ n) (hr : r ^ n = i X) :
    ∃ j : D n →+* K, j.comp (raw n) = i ∧ j (Z n) = ζ ∧ j (S n) = r := by
  obtain ⟨j,hj⟩ := over_any n i hi
  have p := primitive_Z n j
  have hp : j (S n) ^ n = i X := by rw [← map_pow,S_pow,← hj]; rfl
  have hp0 : j (S n) ≠ 0 := by
    intro h
    rw [h,zero_pow (NeZero.ne n)] at hp
    exact hi.ne_zero hp.symm
  obtain ⟨a,-,ha⟩ := p.eq_pow_of_pow_eq_one hz.pow_eq_one
  obtain ⟨c,-,hc⟩ := p.eq_pow_of_pow_eq_one (show (r / j (S n)) ^ n = 1 by rw [div_pow,hp,hr,
    div_self hi.ne_zero])
  obtain ⟨σ,hσ⟩ := root_auto n a ((p.pow_iff_coprime (NeZero.pos n) _).mp (ha.symm ▸ hz))
  obtain ⟨f,fz,fs,fe,-⟩ := D_shift n σ a c hσ
  exact ⟨j.comp f,by rw [RingHom.comp_assoc,fe,hj],by rw [RingHom.comp_apply,fz,map_pow,ha],
    by rw [RingHom.comp_apply,fs,map_mul,map_pow,hc,div_mul_cancel₀ _ hp0]⟩

/-! ### Membership -/

private lemma residue_decomp (e : ℕ+) (x : Ls) :
    x = ∑ i : ZMod e, HahnSeries.single (i.val : ℤ) 1 *
      expand e (contract e (HahnSeries.single (-(i.val : ℤ)) 1 * x)) := by
  ext j
  have h (i : ZMod e) : (e : ℤ) ∣ j - (i.val : ℤ) ↔ i = (j : ZMod e) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [HahnSeries.coeff_sum]
  simp_rw [HahnSeries.coeff_single_mul,one_mul]
  rw [Finset.sum_eq_single_of_mem (j : ZMod e) (Finset.mem_univ _)]
  · rw [coeff_expand,ite_eq_left ((h _).mpr rfl),coeff_contract,
      Int.mul_ediv_cancel' ((h _).mpr rfl),HahnSeries.coeff_single_mul]
    simp
  · intro i _ hi
    rw [coeff_expand_of_not_dvd _ _ (mt (h _).mp hi)]

lemma int_mem (x : Ls) : mapHom (algebraMap ℤ ℂ) x ∈ D n := by
  rw [residue_decomp ⟨n,NeZero.pos n⟩ x,map_sum]
  apply sum_mem
  intro i _
  rw [map_mul, mapHom_single, map_one]
  erw [mapHom_expand]
  apply mul_mem
  · have h : s ^ i.val ∈ D n := pow_mem (S n).property _
    simpa [s,HahnSeries.single_pow] using h
  · exact (baseD n _).property

lemma fg_mem (L : Submodule ℤ ℂ) (h : L.FG) (hL : ∀ c ∈ L, HahnSeries.C c ∈ D n)
    (x : Cf) (hx : ∀ j, x.coeff j ∈ L) :
    x ∈ D n := by
  have := Module.Finite.iff_fg.mpr h
  let b := Module.Free.chooseBasis ℤ L
  let y (j) : L := ⟨_,hx j⟩
  let t (i) : Ls := mkOfBound (fun j => b.repr (y j) i) x.order (fun j hj => by
    have : y j = 0 := Subtype.ext ((hasOrder_order x).coeff_eq_zero hj)
    rw [this,map_zero]; rfl)
  have e : x = ∑ i, mapHom (algebraMap ℤ ℂ) (t i) * HahnSeries.C (b i).val := by
    ext j
    simp_rw [HahnSeries.coeff_sum,HahnSeries.C_apply,HahnSeries.coeff_mul_single,
      sub_zero,coeff_mapHom,t,coeff_mkOfBound]
    change (y j).val = _
    simpa [-Module.Basis.sum_repr,zsmul_eq_mul] using (congrArg L.subtype (b.sum_repr (y j))).symm
  rw [e]
  exact sum_mem fun i _ => mul_mem (int_mem n _) (hL _ (b i).property)


open scoped Matrix

lemma diag_eq (ha : σ (root n) = root n ^ a) (v : Row n) :
    v ᵥ* diag (cyc n σ) = ![v 0,v 1 * a] := by
  rw [root,cyc_root,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one,one_mul] at ha
  exact row_ext (diag_zero _) ((diag_one _).trans (by rw [ZMod.injective_stdAddChar ha]; rfl))

variable {k : ℕ} {v : Row n}

open IntermediateField in
lemma torsion_mem [Weighted] (hk : k = 2 ∨ k = 3) (hv : v ≠ 0) :
    expansion n (torsion k v) ∈ D n := by
  obtain ⟨L,hL,m⟩ := small_torsion hk hv
  let F := ℚ⟮root n⟯
  apply fg_mem n (L ⊓ F.toSubalgebra.toSubmodule.restrictScalars ℤ) (hL.of_le inf_le_left)
  · have hi : IsIntegral ℚ (root n) :=
      .of_pow (NeZero.pos n) (by rw [(primitive n).pow_eq_one]; exact isIntegral_one)
    rintro c ⟨-,hc⟩
    change c ∈ ℚ⟮root n⟯.toSubalgebra at hc
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic] at hc
    induction hc using Algebra.adjoin_induction with
    | mem c hc => obtain rfl : c = root n := hc; exact (Z n).property
    | algebraMap r =>
      rw [← RingHom.comp_apply,
        show (HahnSeries.C : ℂ →+* Cf).comp (algebraMap ℚ ℂ) = algebraMap ℚ _ from
          Subsingleton.elim ..]
      exact (D n).algebraMap_mem r
    | add => rw [map_add]; exact add_mem ‹_› ‹_›
    | mul => rw [map_mul]; exact mul_mem ‹_› ‹_›
  · intro j
    refine ⟨m j,(Fields.fixed_iff_mem F _).mp ?_⟩
    intro g
    have h : g.toRingEquiv (root n) = root n ^ 1 :=
      (g.commutes (AdjoinSimple.gen _ _)).trans (pow_one _).symm
    have e : ![v 0,v 1 * ((1:ℕ) : ZMod n)] = v := row_ext rfl (by simp)
    change g.toRingEquiv _ = _
    rw [← auto_coeff, auto_torsion _ hk hv, diag_eq n _ 1 h,e]

open UpperHalfPlane ModularForm ModularGroup

lemma shift_expansion {l : ℤ} {f : ℍ → ℂ} (hf : Weak n l f) :
    expansion n (f ∣[l] (T ^ (c : ℤ))) = rescale (rootU n ^ c) (expansion n f) := by
  apply HasExpansion.eq
  apply Filter.Eventually.of_forall
  intro τ
  rw [hasSumAt_rescale,SL_slash_apply]
  have e : (↑(rootU n ^ c) : ℂ) * q n τ = q n (T ^ (c : ℤ) • τ) := by
    rw [Units.val_pow_eq_pow_val,rootU,IsUnit.unit_spec,root,← Int.cast_one,ZMod.stdAddChar_coe,
      Int.cast_one,q,q,Function.Periodic.qParam,Function.Periodic.qParam,← Complex.exp_nat_mul,
      ← Complex.exp_add,coe_T_zpow_smul_eq]
    push_cast
    congr 1; ring
  rw [e]
  convert hf.hasSum _ using 1
  simp [denom,coe_T_zpow,-map_zpow,-zpow_natCast]

/-- Indexing action under ζ→ζᵃ and s→ζᶜs. -/
def index (v : Row n) : Row n := ![v 0,v 0 * c + v 1 * a]

lemma index_row (ha : σ (root n) = root n ^ a) :
    index n a c v =
      (v ᵥ* diag (cyc n σ)) ᵥ* (MixedTate.Modular.red n (T ^ (c : ℤ))).val := by
  rw [diag_eq n σ a ha]
  apply row_ext <;> simp [index,Matrix.vecMul,dotProduct,Fin.sum_univ_two,coe_T_zpow,
    -zpow_natCast,-map_zpow]


variable [Weighted]

def entry (hk : k = 2 ∨ k = 3) (hv : v ≠ 0) : D n :=
  ⟨_,torsion_mem n hk hv⟩

lemma transform_entry (ha : σ (root n) = root n ^ a)
    (hk : k = 2 ∨ k = 3) (hv : v ≠ 0) (hw : index n a c v ≠ 0) :
    transform n σ c (entry n hk hv).val = (entry n hk hw).val := by
  change rescale (rootU n ^ c) (auto σ (expansion n (torsion k v))) = expansion n _
  rw [auto_torsion _ hk hv,index_row n σ a c ha,← slash_torsion hk,
    shift_expansion n c (weak_torsion hk (diag_ne hv _))]

lemma conjugate_entry (j : D n →+* K) (g : K →+* K)
    (hb : (g.comp j).comp (raw n) = j.comp (raw n))
    (hz : g (j (Z n)) = j (Z n) ^ a)
    (hs : g (j (S n)) = j (Z n) ^ c * j (S n)) (hv : v ≠ 0) :
    ∃ hw : index n a c v ≠ 0, ∀ {k : ℕ} (hk : k = 2 ∨ k = 3),
      g (j (entry n hk hv)) = j (entry n hk hw) := by
  have hp := primitive_Z n j
  obtain ⟨σ,hσ⟩ := root_auto n a ((hp.pow_iff_coprime (NeZero.pos n) _).mp (by
    rw [← hz]; exact hp.map_of_injective g.injective))
  have hw : index n a c v ≠ 0 := by
    rw [index_row n σ a c hσ]; exact deck_ne (diag_ne hv _) _
  obtain ⟨f,fz,fs,fb,ft⟩ := D_shift n σ a c hσ
  have e : g.comp j = j.comp f := by
    apply D_ext
    · simp [hz,fz]
    · simp [hs,fs]
    · rw [hb,RingHom.comp_assoc,fb]
  refine ⟨hw,fun {k} hk => ?_⟩
  rw [← RingHom.comp_apply,e,RingHom.comp_apply]
  exact congrArg j (Subtype.ext ((ft _).trans (transform_entry n σ a c hσ hk hv hw)))

end OAI.NumberTheory.Transcendence.Modularity.EC.TateCurve.Level
