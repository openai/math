module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.BorelStatement
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.BorelInterpolation
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableExtension
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsFields
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

/-!
# Rank upper bound

Final assembly for `BorelBound`. Cycles for the period argument are actual
bar cycles (not homology classes). We needn't establish descent to homology
for arbitrary invariant tensors. In the direction we need, we know that a
representative for a given functional exists, matching on actual cycles.

The sole assembly input is `StageAdditivity`, giving compatibility of the
stage map to telescope homology with stabilization and doubling.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel

open Stable Cx

variable {m : ℕ}

section Pair
variable {X Y : Type} [Group X] [Group Y]

abbrev Ch (X : Type) [Group X] (m : ℕ) := (Chains X).E (-(m:ℤ))

def projQ (v : Tuple.Index m → X) : ℚ →+ (Co X m →L[ℂ] ℂ) where
  toFun q := (q:ℂ) • ContinuousLinearMap.proj v
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_mul]

def pair : Ch X m →+ (Co X m →L[ℂ] ℂ) :=
  Tuple.desc (fun {n} h v => projQ (v ∘ Fin.cast (by omega)))

lemma pair_single (v : Tuple.Index m → X) (q) (a : Co X m) :
    pair (Tuple.single rfl v q) a = (q:ℂ) * a (fun i => v i * (v 0)⁻¹) := by
  rw [pair, Tuple.desc, Tuple.single, SC.singleDesc_single]
  rfl

lemma pair_inv_single {a : Co X m} (h : Invariant a) (v) (q) :
    pair (Tuple.single rfl v q) a = (q:ℂ) * a v := by
  rw [pair_single]
  exact congrArg ((q:ℂ) * ·) (congrFun (h _) v)

def test (a : Co X m) : Ch X m →+ ℂ where
  toFun x := pair x a
  map_zero' := by simp
  map_add' := by simp

def dualCo (f : Ch X m →+ ℂ) : Co X m :=
  fun v => f (Tuple.single rfl v 1)

lemma dual_inv (f : Ch X m →+ ℂ) : Invariant (dualCo f) :=
  fun g => funext fun v => congrArg (fun u : ℚ →+ Ch X m => f (u 1)) (Tuple.single_mul rfl v g)

lemma dual_test {a : Co X m} (h : Invariant a) :
    dualCo (test a) = a := funext fun v => by simp [dualCo,test,pair_inv_single h]

lemma test_dual (f : Ch X m →+ ℂ) :
    test (dualCo f) = f := by
  refine AddMonoidHom.ext fun x => ?_
  induction x using Tuple.induction with
  | zero => simp
  | add x y i j => simp [i,j]
  | single n h v q =>
    have : n = m := by omega
    subst n
    rw [show test _ _ = _ from pair_inv_single (dual_inv f) v q]
    change (q:ℂ) * f (Tuple.single _ _ _) = _
    simpa [Rat.smul_def] using (map_rat_smul (f.comp (Tuple.single h v)) q 1).symm

def boundary : Ch X (m+1) →+ Ch X m := (Chains X).d (by omega)

lemma dual_boundary (f : Ch X m →+ ℂ) :
    dualCo (f.comp boundary) = cob (dualCo f) := by
  funext v
  rw [dualCo, AddMonoidHom.comp_apply, boundary, Tuple.d_single, map_sum]
  simp [cob,dualCo,map_zsmul,sign_natCast]

lemma pair_cob (x : Ch X (m+1)) {a : Co X m} (h : Invariant a) :
    pair x (cob a) = pair (boundary x) a := by
  have t : test (cob a) = (test a).comp boundary := by
    have e := dual_boundary (test a)
    rw [dual_test h] at e
    rw [← e, test_dual]
  exact DFunLike.congr_fun t x

lemma pair_pre (φ : X →* Y) (x : Ch X m) (a : Co Y m) :
    pair x (pre φ a) = pair ((chainsMap φ).f _ x) a := by
  induction x using Tuple.induction with
  | zero => simp
  | add x y i j => simp [i,j]
  | single n h v q =>
    have : n = m := by omega
    subst n
    rw [Tuple.map_single, pair_single, pair_single]
    simp [pre, Function.comp_def]

open Reduction in
lemma pair_eq {x : Ch X (m+1)} (hx : (Chains X).Cycle x)
    {a b} (h : a - b ∈ negligible X m) : pair x a = pair x b := by
  rw [← sub_eq_zero, ← map_sub]
  refine closure_minimal ?_ (isClosed_eq (pair x).continuous continuous_const) h
  rintro _ ⟨c,hc,rfl⟩
  change pair x _ = 0
  rw [pair_cob x hc, boundary, hx.d_zero, map_zero]
  rfl

lemma lift_cochain (l : GH X (-(m:ℤ)) →+ ℂ) :
    ∃ a : Co X m, Invariant a ∧ cob a = 0 ∧
      ∀ x : Ch X m, (Chains X).Cycle x → pair x a = l ((Chains X).cl x) := by
  let d := (Chains X).d (i := -(m:ℤ)) rfl
  let S := LinearMap.ker (show _ →ₗ[ℚ] _ from LinearMap.mk d.toAddHom (map_rat_smul d))
  let p : S →+ ℂ := l.comp ((Chains X).cyclesCl _)
  obtain ⟨t,e⟩ := LinearMap.exists_extend (show _ →ₗ[ℚ] _ from LinearMap.mk p.toAddHom (map_rat_smul p))
  let f := t.toAddMonoidHom
  have agree (x) (hx : (Chains X).Cycle x) : f x = l ((Chains X).cl x) := by
    rw [cl_def hx]
    exact DFunLike.congr_fun e ⟨x,hx⟩
  refine ⟨_,dual_inv f,?_,fun x hx => ?_⟩
  · rw [← dual_boundary]
    funext v
    rw [dualCo, AddMonoidHom.comp_apply, boundary, agree _ (cycle_d _ _), cl_d, map_zero]
    rfl
  · rw [← agree x hx]
    exact DFunLike.congr_fun (test_dual f) x

end Pair

open Reduction Matrix CategoryTheory
open scoped Matrix.Norms.Operator

/-- Bar cycles. -/
abbrev Cy (X : Type) [Group X] (m : ℕ) := (Chains X).cycles (-(m:ℤ))

section

variable {X Y Z : Type} [Group X] [Group Y] [Group Z]

def onCy (f : X →* Y) (z : Cy X m) : Cy Y m :=
  ⟨(chainsMap f).f _ z.val, Cx.Cycle.map z.property _⟩

def clCy (z : Cy X m) : GH X (-(m:ℤ)) :=
  (Chains X).cl z.val

lemma cl_onCy (f : X →* Y) (z : Cy X m) : clCy (onCy f z) = GH.push f (clCy z) :=
  (Cx.Hom.H_cl _ z.property).symm

lemma clCy_surjective : Function.Surjective (@clCy m X _) :=
  fun x => let ⟨z,hz,e⟩ := Cx.cl_surj x; ⟨⟨z,hz⟩,e⟩

end

variable {r : ℕ} {D F : Type} [CommRing D]

abbrev Limit (D : Type) [CommRing D] (m : ℕ) := (TelGL.obj (.of D)).H (-(m:ℤ))

section
variable [CommRing F]

def limitMap (g : D →+* F) : Limit D m →+ Limit F m :=
  (TelGL.map (CommRingCat.ofHom g)).H _

def stage (D : Type) [CommRing D] (m r : ℕ) :
    GH (GL (Rows r) D) (-(m:ℤ)) →+ Limit D m :=
  (generalLinear D).stage (-(m:ℤ)) r

lemma stage_natural (g : D →+* F) (x) :
    stage F m r (GH.push (GeneralLinearGroup.map g) x) =
      limitMap g (stage D m r x) := by
  have h := congrArg (fun f => Cx.Hom.H f (-(m:ℤ)))
    ((intoTelGL r).naturality (CommRingCat.ofHom g))
  rw [comp_H, comp_H] at h
  exact DFunLike.congr_fun h x

def value (g : D →+* F) (z : Cy (GL (Rows r) D) m) : Limit F m :=
  limitMap g (stage D m r (clCy z))

lemma value_surj (g : D →+* F) (h : Function.Surjective (limitMap (m := m) g))
    (x : Limit F m) : ∃ r, x ∈ Set.range (value (r := r) g) := by
  obtain ⟨x,rfl⟩ := h x
  obtain ⟨r,y,e⟩ := telGL_surj x
  obtain ⟨z,hz⟩ := clCy_surjective (X := GL (Rows r) D) y
  refine ⟨r,z,?_⟩
  rw [value, hz]
  exact congrArg _ e

variable (g : D →+* F)

lemma value_stab (ha : StageAdditivity) (hm : 2 ≤ m) (z : Cy (GL (Rows r) D) m) :
    value g (onCy (enlarge false) z) = value g z := by
  rw [value, value, cl_onCy]
  have d : -(m:ℤ) < 0 := by omega
  exact congrArg (limitMap g) ((ha (generalLinear D) d).stab d (clCy z))

lemma value_dbl (ha : StageAdditivity) (hm : 2 ≤ m) (z : Cy (GL (Rows r) D) m) :
    value g (onCy (enlarge true) z) = value g z + value g z := by
  rw [value, value, cl_onCy, ← map_add]
  have d : -(m:ℤ) < 0 := by omega
  exact congrArg (limitMap g) ((ha (generalLinear D) d).dbl (clCy z))

end

variable {S : Type} [Fintype S] [Nonempty S]

def pairing (e : D →+* R S) (z : Cy (GL (Rows r) D) m) :
    Tensor (Arch S r) m →ₗ[ℂ] ℂ :=
  (pair (onCy (GeneralLinearGroup.map e) z).val).toLinearMap.comp periods

omit [Nonempty S] in
lemma pairing_apply (e : D →+* R S) (z : Cy (GL (Rows r) D) m) (t) :
    pairing e z t = pair z.val (pre (GeneralLinearGroup.map e) (periods t)) :=
  (pair_pre _ _ _).symm

omit [Nonempty S] in
lemma pairing_enlarge (e : D →+* R S) (z : Cy (GL (Rows r) D) m) (b)
    {u : Tensor (Arch S (r+1)) m} (hu : Sliding u) :
    pairing e z (restrict b u) = pairing e (onCy (enlarge b) z) u := by
  rw [pairing_apply, pairing_apply, ← periods_enlarge b hu]
  change _ = pair ((chainsMap _).f _ z.val) _
  rw [← pair_pre, pre_comp, pre_comp,
    show GeneralLinearGroup.map e ∘ enlarge (r := r) b =
      enlarge b ∘ GeneralLinearGroup.map e from funext (enlarge_natural e b)]

variable [Field F] (f : F →+* R S) (g : D →+* F)

def data (ha : StageAdditivity) (hm : 2 ≤ m) : PeriodData (Limit F m) S m where
  Cyc r := Cy (GL (Rows r) D) m
  value _ := value g
  period _ := pairing (f.comp g)
  next _ b := onCy (enlarge b)
  stab _ := value_stab g ha hm
  dbl _ := value_dbl g ha hm
  compat _ z b _ ht := pairing_enlarge _ z b ht

variable [CharZero F]

lemma exists_rep (ha : StageAdditivity) (hm : 2 ≤ m)
    (h : Good (f.comp g).range) (big : 2 * (2*m + 1) ≤ size r)
    (l : Limit F m →ₗ[ℚ] ℂ) :
    ∃ t, (data f g ha hm).Rep l r t := by
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨a,hi,hz,eq⟩ := lift_cochain (l.toAddMonoidHom.comp (stage F _ r))
    obtain ⟨t,ht,n⟩ := represents f g h (by simpa) a hi hz
    refine ⟨t,ht,fun z => ?_⟩
    let v : Cy (GL (Rows r) D) (m + 1) := z
    change pairing (f.comp g) v t = l (value g v)
    erw [pairing_apply, pair_eq v.property n, pair_pre, eq _ (Cx.Cycle.map v.property _)]
    change l (stage F _ r (clCy (onCy (GeneralLinearGroup.map g) v))) = _
    erw [cl_onCy, stage_natural, value]

open Filter

theorem bound (ha : StageAdditivity) (hm : 2 ≤ m)
    (h : Good (f.comp g).range)
    (surj : Function.Surjective (limitMap (m := m) g)) :
    Module.Finite ℚ (Limit F m) ∧
      Module.finrank ℚ (Limit F m) ≤ if Even m then 0 else Fintype.card S := by
  refine (data f g ha hm).bound hm ?_ ?_
  · exact top_unique fun x _ => Submodule.subset_span (value_surj g surj x)
  · intro l
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (2 * (2*m + 1))] with r hr
    exact exists_rep f g ha hm h (hr.trans (lt_size r).le) l

/-! ## Minkowski lattice input -/

open NumberField

variable (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]

def arch : K →+* R (InfinitePlace K) := RingHom.pi fun v => v.embedding

open mixedEmbedding

lemma good_arch : Good ((arch K).comp (algebraMap (𝓞 K) K)).range where
  finite B := by
    refine ((Embeddings.finite_of_norm_le K ℂ B).image (arch K)).subset ?_
    rintro _ ⟨⟨x,rfl⟩,h⟩
    exact ⟨x,⟨x.property, fun φ => (InfinitePlace.norm_embedding_eq
      (InfinitePlace.mk φ) (x:K)).ge.trans ((norm_le_pi_norm (arch K x) _).trans h)⟩,rfl⟩
  unit := by
    rintro _ ⟨x,rfl⟩ h
    change arch K x ≠ 0 at h
    exact (isUnit_iff_ne_zero.mpr (ne_zero_of_map h)).map (arch K)
  cover := by
    classical
    let b := latticeBasis K
    let B := ∑ i, ‖b i‖
    have p : 0 ≤ B := by unfold B; positivity
    refine ⟨B,p, fun x => ?_⟩
    let y : mixedSpace K := (0, fun v => x v.val)
    obtain ⟨z,e⟩ := (mem_span_latticeBasis K).mp (ZSpan.floor b y).property
    change mixedEmbedding K z = _ at e
    refine ⟨arch K z,⟨z,rfl⟩,(pi_norm_le_iff_of_nonneg p).mpr fun v => ?_⟩
    have h : ‖y - mixedEmbedding K z‖ ≤ B := by
      rw [e]; exact ZSpan.norm_fract_le b y
    exact (norm_le_pi_norm (y - mixedEmbedding K z).2
      ⟨v,IsTotallyComplex.isComplex v⟩).trans ((norm_snd_le _).trans h)

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable

theorem BorelBound.assemblyStep (h : StageAdditivity) : BorelBound :=
  fun K _ _ _ _ hm surj => Borel.bound _ _ h hm (Borel.good_arch K) surj

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable
