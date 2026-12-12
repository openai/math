module

public import OAI.NumberTheory.Transcendence.Deep.Weil.Coh
public import OAI.NumberTheory.Transcendence.Deep.Weil.Moments
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Spectral profiles for cohomology

We attach a profile to a cohomology endomorphism. Main features:

* products multiply profiles;
* hard Lefschetz with compatible class implies HL properties of profiles;
* short exactness gives inequalities for profiles;
* duality upgrades bounds for all embeddings to purity.

Also algebra lemmas for projective space, in particular extracting
the hyperplane action on a line from the trace.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open Function (Injective Surjective Bijective Exact)

namespace OAI.NumberTheory.Transcendence.Deep.Weil.Coh

open SpecCycle Profile

variable {A B C D : Coh} {q d : ℕ} {i j k : ℤ}

lemma pow_app (f : A ⟶ A) (m : ℕ) (i : ℤ) :
    Hom.app (End.of f ^ m) i = f.app i ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    change Hom.app (f ≫ _) _ = _
    rw [comp_app, ih]
    rfl

/-- Weight normalization on cohomology morphisms. -/
def nf (q : ℕ) (f : A ⟶ B) : A ⟶ B where
  app i := (amp q i)⁻¹ • f.app i
  map_cup := by
    rintro i j _ rfl x y
    rw [LinearMap.smul_apply, f.map_cup, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul (B.cup _), LinearMap.smul_apply, map_smul,
      amp_add, mul_inv, mul_smul]

lemma nf_pow_app (hq : 0 < q) (f : A ⟶ A) (m : ℕ) (i : ℤ) :
    (nf (q^m) (End.of f ^ m)).app i = (nf q f).app i ^ m := by
  dsimp only [nf]
  rw [amp_pow hq, pow_app, smul_pow, inv_pow]

/-- Compatibility of two operators with a morphism. -/
def Compatible (f : A ⟶ A) (g : B ⟶ B) (a : A ⟶ B) : Prop :=
  f ≫ a = a ≫ g

variable {f : A ⟶ A} {g : B ⟶ B} {a : A ⟶ B}

lemma Compatible.app (h : Compatible f g a) (i : ℤ) :
    a.app i ∘ₗ f.app i = g.app i ∘ₗ a.app i :=
  congrArg (fun u => Hom.app u i) h

lemma Compatible.comm (h : Compatible f g a) (i : ℤ) (x : A.M i) :
    a.app i (f.app i x) = g.app i (a.app i x) :=
  DFunLike.congr_fun (h.app i) x

lemma Compatible.norm (h : Compatible f g a) (q : ℕ) : Compatible (nf q f) (nf q g) a := by
  unfold Compatible
  ext i x
  simp only [comp_app, nf, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
  rw [h.comm]

/-- Normalized spectral profile of a Frobenius operator. -/
def profile (q : ℕ) (f : A ⟶ A) : Profile :=
  ∑ i ∈ A.degrees, stamp i (specCycle ((nf q f).app i))

lemma pc_profile (q : ℕ) (f : A ⟶ A) (i : ℤ) :
    pc i (profile q f) = specCycle ((nf q f).app i) := by
  simp only [profile, map_sum, pc_stamp, Finset.sum_ite_eq]
  split
  · rfl
  · rename_i h
    have := vanishes h
    rw [specCycle_subsingleton]

lemma pc_nonneg (q : ℕ) (f : A ⟶ A) (i : ℤ) :
    0 ≤ pc i (profile q f) := by rw [pc_profile]; exact specCycle_nonneg _

lemma pc_vanishes (q : ℕ) (f : A ⟶ A) (i : ℤ) (hi : i ∉ A.degrees) :
    pc i (profile q f) = 0 := by
  have := vanishes hi
  rw [pc_profile, specCycle_subsingleton]

lemma pc_unnormalize (q : ℕ) (f : A ⟶ A) (i : ℤ) :
    eAtom (amp q i) * pc i (profile q f) = specCycle (f.app i) := by
  rw [pc_profile, ← specCycle_smul]
  dsimp only [nf]
  rw [smul_smul, mul_inv_cancel₀ (amp_ne _ _), one_smul]

lemma pc_pow (hq : 0 < q) (f : A ⟶ A) (m : ℕ) (i : ℤ) :
    pc i (profile (q^m) (End.of f ^ m)) = powAtoms m (pc i (profile q f)) := by
  rw [pc_profile, pc_profile, nf_pow_app hq, specCycle_pow]

lemma count_profile (q m : ℕ) (f : A ⟶ A) :
    count q m (profile q f) = eTrace (End.of f ^ m) := by
  rw [eTrace_sum, count_def, euler_sum _ _ (pc_vanishes q f), map_sum]
  simp only [pow_app, map_zsmul, pc_unnormalize, moment_specCycle]

lemma Compatible.le (h : Compatible f g a) (hi : Injective (a.app i)) (q : ℕ) :
    pc i (profile q f) ≤ pc i (profile q g) := by
  rw [pc_profile, pc_profile]
  exact specCycle_le_of_injective hi ((h.norm q).app i)

lemma Compatible.eq (h : Compatible f g a) (hi : Bijective (a.app i)) (q : ℕ) :
    pc i (profile q f) = pc i (profile q g) := by
  rw [pc_profile, pc_profile]
  exact specCycle_of_bijective hi ((h.norm q).app i)

lemma nf_fix {h : A.M 2} (hq : 0 < q) (hf : f.app 2 h = (q : ℂ) • h) :
    (nf q f).app 2 h = h := by
  have hne : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [nf, hf, amp_two hq, hne]

/-- Lefschetz symmetry and primitive part. -/
lemma LClass.profile_hl {h : A.M 2} (L : A.LClass d h)
    (hf : (nf q f).app 2 h = h) :
    HL d (profile q f) where
  nonneg := pc_nonneg q f
  pal := by
    apply isPal_of_low
    intro i hi
    obtain ⟨n,hn⟩ : ∃ n : ℕ, i = (d:ℤ)-n := ⟨((d:ℤ)-i).toNat, by omega⟩
    rw [pc_profile, pc_profile]
    symm
    apply specCycle_of_bijective (L.bijective n (k := 2*(d:ℤ)-i) (by omega) hn)
    ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, (nf q f).maps.powMul, hf]
  prim_nonneg i hi := by
    rw [prim, sub_nonneg, pc_profile, pc_profile]
    apply specCycle_le_of_injective (L.inj (show 2+(i-2)=i by omega) (by omega))
    ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Hom.map_cup, hf]

/-! ### Duality criterion -/

private lemma partner {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module ℂ X] [Module ℂ Y]
    [Module.Finite ℂ X] [Module.Finite ℂ Y]
    (f : Module.End ℂ X) (g : Module.End ℂ Y) (p : X →ₗ[ℂ] Y) (a : ℂ)
    (hn : ∃ x, p x ≠ 0) (he : ∀ x, g (p x) = a • p (f x)) :
    ∃ b, eAtom b ≤ specCycle f ∧ eAtom (a*b) ≤ specCycle g := by
  classical
  let im := LinearMap.range p
  obtain ⟨x,hx⟩ := hn
  have : Nontrivial im :=
    ⟨⟨p.rangeRestrict x, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
  let g' : Module.End ℂ im := g.restrict (by
    rintro _ ⟨y,rfl⟩
    exact ⟨a • f y, by rw [he, map_smul]⟩)
  obtain ⟨z,hz⟩ := g'.exists_eigenvalue
  have hz' := (eAtom_le_specCycle _ _).mpr hz
  have hg : specCycle g' ≤ specCycle g :=
    specCycle_le_of_injective im.subtype_injective rfl
  have hf : specCycle g' ≤ specCycle (a • f) := by
    apply specCycle_le_of_surjective p.surjective_rangeRestrict
    ext x
    change p (a • f x) = g (p x)
    rw [he, map_smul]
  have hm := (eAtom_le (specCycle_nonneg _)).mp (hz'.trans hf)
  rw [specCycle_smul] at hm
  obtain ⟨u,hu,b,hb,rfl⟩ := Finset.mem_mul.mp
    (MonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.mpr hm))
  have : a = u := by simpa [Finsupp.mem_support_iff, coeff_eAtom] using hu
  subst u
  exact ⟨b, (eAtom_le (specCycle_nonneg _)).mpr (Finsupp.mem_support_iff.mp hb), hz'.trans hg⟩

private lemma atom_sq (h0 : Injective (f.app 0)) {a : ℂ}
    (ha : eAtom a ≤ specCycle (f.app 0)) :
    a ≠ 0 ∧ eAtom (a*a) ≤ specCycle (f.app 0) := by
  obtain ⟨x,hx⟩ := ((eAtom_le_specCycle _ _).mp ha).exists_hasEigenvector
  constructor
  · intro h
    exact hx.2 (h0 (by rw [hx.apply_eq_smul, h, zero_smul, map_zero]))
  · rw [eAtom_le_specCycle]
    have he : A.cup (zero_add 0) x x ∈ Module.End.eigenspace (f.app 0) (a*a) := by
      rw [Module.End.mem_eigenspace_iff, f.map_cup, hx.apply_eq_smul,
        map_smul (A.cup (zero_add 0)), LinearMap.smul_apply, map_smul, mul_smul]
    intro (hbot : Module.End.eigenspace _ _ = ⊥)
    rw [hbot] at he
    exact hx.2 (A.reduced _ he)

def Pure (q : ℕ) (f : A ⟶ A) : Prop := ∀ i, PureCycle q i (specCycle (f.app i))

theorem pure_of_small (hq : 1 < q) (pd : A.PD (2*(d:ℤ)))
    (pal : IsPal d (profile q f))
    (sm : Profile.Small (profile q f)) (h0 : Injective (f.app 0))
    (hc : ∀ m : ℕ, 0 < m → ∃ n : ℕ, count q m (profile q f) = n) :
    Pure q f := by
  intro i
  rw [← pc_unnormalize q]
  refine Profile.pureCycle hq hc (small_upgrade sm (pc_nonneg _ _ _) ?_ ?_) (pc_nonneg q f) _
  · rw [pc_profile, show (nf q f).app 0 = f.app 0 by simp [nf]]
    exact fun _ => atom_sq h0
  · intro i a ha
    let n := 2*(d:ℤ)
    rw [pc_profile, eAtom_le_specCycle] at ha
    obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
    let p := (A.cup (sub_add_cancel n i)).flip x
    have p_ne : ∃ y, p y ≠ 0 := by
      by_contra! hz
      exact hx.2 (pd.eq_zero (sub_add_cancel n i) hz)
    obtain ⟨b,hb,hz⟩ := partner ((nf q f).app _) ((nf q f).app _) p a p_ne (by
      intro y
      simp only [p, LinearMap.flip_apply]
      rw [Hom.map_cup, hx.apply_eq_smul, map_smul])
    refine ⟨n-i,b,?_,?_⟩
    · rwa [pc_profile]
    · rwa [← pal 0, sub_zero, pc_profile]

/-! ### Products and disjoint unions -/

namespace DisjointUnion

variable {ι : Type} {X : ι → Coh} {t : ∀ j, A ⟶ X j} (ht : DisjointUnion t)
include ht

lemma component_inj {k : ∀ j, X j ⟶ X j} (h : ∀ j, Compatible f (k j) (t j))
    (hf : Injective (f.app i)) (j : ι) :
    Injective ((k j).app i) := by
  classical
  intro x y he
  obtain ⟨z,hz⟩ := (ht i).2 (Pi.single j (x-y))
  have h0 : z = 0 := by
    apply hf
    rw [map_zero]
    apply (ht i).1
    rw [map_zero]
    funext j'
    have h' : (t j').app i z = _ := congrFun hz j'
    rw [LinearMap.pi_apply, (h j').comm, h', Pi.zero_apply]
    by_cases hj : j' = j
    · subst j'
      rw [Pi.single_eq_same, map_sub, he, sub_self]
    rw [Pi.single_eq_of_ne hj, map_zero]
  rw [h0, map_zero] at hz
  exact sub_eq_zero.mp (by simpa using congrFun hz.symm j)

variable [Fintype ι]

lemma spec_sum {k : ∀ j, X j ⟶ X j} (h : ∀ j, Compatible f (k j) (t j)) (i : ℤ) :
    specCycle (f.app i) = ∑ j, specCycle ((k j).app i) := by
  rw [← specCycle_pi]
  apply specCycle_of_bijective (ht i)
  ext x j
  exact (h j).comm i x

lemma profile_sum {k : ∀ j, X j ⟶ X j} (h : ∀ j, Compatible f (k j) (t j)) (q : ℕ) :
    profile q f = ∑ j, profile q (k j) := by
  apply pc_ext
  intro i
  rw [map_sum]
  simp only [pc_profile]
  exact ht.spec_sum (fun j => (h j).norm q) i

lemma pure {k : ∀ j, X j ⟶ X j} (h : ∀ j, Compatible f (k j) (t j))
    (hs : ∀ j, Pure q (k j)) :
    Pure q f := by
  intro i
  rw [ht.spec_sum h i]
  exact PureCycle.sum _ _ fun j _ => hs j i

end DisjointUnion

lemma IsPoint.profile_id (p : A.IsPoint) (q : ℕ) :
    profile q (𝟙 A) = 1 := by
  apply pc_ext
  intro i
  rw [pc_profile, pc_one]
  split
  · rename_i h
    subst i
    rw [show (nf q (𝟙 A)).app 0 = (1 : Module.End ℂ _) by simp [nf]; rfl,
      specCycle_one, p.rank, Nat.cast_one]
  rename_i h
  have := p.van h
  exact specCycle_subsingleton _

namespace Product

open scoped DirectSum TensorProduct

private lemma sum_lof (x : XSum A B k) :
    ∑ i ∈ A.degrees, DirectSum.lof ℂ _ _ i (x i) = x := by
  classical
  refine (Finset.sum_subset ?_ ?_).symm.trans (DirectSum.sum_support_of x)
  · intro i hi
    by_contra hn
    have := vanishes hn
    exact DFinsupp.notMem_support_iff.mpr (Subsingleton.elim _ _) hi
  · intro i _ hi
    rw [DFinsupp.notMem_support_iff.mp hi, map_zero]

private lemma spec_sum {u : A ⟶ C} {v : B ⟶ C} (p : Product u v)
    {F : C ⟶ C} (hu : Compatible f F u) (hv : Compatible g F v) (k : ℤ) :
    specCycle (F.app k) =
      ∑ i ∈ A.degrees, specCycle (f.app i) * specCycle (g.app (k-i)) := by
  simp only [← specCycle_tensor]
  let e := LinearEquiv.ofBijective _ (p k)
  apply specCycle_sum _ _ (fun i => e.toLinearMap ∘ₗ DirectSum.lof ℂ _ _ i)
    (fun i => DirectSum.component ℂ _ _ i ∘ₗ e.symm.toLinearMap)
  · ext x
    rw [LinearMap.sum_apply]
    change ∑ i ∈ A.degrees, e (DirectSum.lof ℂ _ _ i (e.symm x i)) = x
    rw [← map_sum, sum_lof, e.apply_symm_apply]
  · intro i _
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact DirectSum.component.lof_self ..
  · intro i _
    change (crossSum u v k ∘ₗ _) ∘ₗ _ = _ ∘ₗ crossSum u v k ∘ₗ _
    refine TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, crossSum_lof,
      TensorProduct.map_tmul, cross_tmul, hu.comm, hv.comm, Hom.map_cup]

lemma profile_mul {u : A ⟶ C} {v : B ⟶ C} (p : Product u v)
    {F : C ⟶ C} (hu : Compatible f F u) (hv : Compatible g F v) (q : ℕ) :
    profile q F = profile q f * profile q g := by
  apply pc_ext
  intro k
  have hs : (profile q f).coeff.support ⊆ A.degrees := by
    intro i hi
    by_contra hn
    exact Finsupp.mem_support_iff.mp hi (pc_vanishes q f i hn)
  rw [pc_mul, Finset.sum_subset hs]
  · simp only [pc_profile]
    exact spec_sum p (hu.norm q) (hv.norm q) k
  · intro i _ hi
    have hz : pc i (profile q f) = 0 := Finsupp.notMem_support_iff.mp hi
    rw [hz, zero_mul]

end Product

/-! ### Spectral inequality from splicing MV twice

```
       T
       |
       v
       A ----> B
       |       |
       v       v
       C ----> D ----> U
               |       |
               v       v
               V ----> W
```

A has a weak Lefschetz isomorphism from T. All other letters except D
have pure weights, and compatible operators.
-/

section

private lemma compose_exact {X Y Z W : Type} [Zero W]
    {i : X → Y} {j : Y → Z} {k : Z → W} (hi : Surjective i) (h : Exact j k) :
    Exact (j ∘ i) k := by
  intro z
  rw [h, Set.range_comp, hi.range_eq, Set.image_univ]

variable {T U V W : Coh}

/-- Spectral sandwich in an overlap of MV squares. -/
theorem MV.sandwich (q : ℕ) {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}
    {u : D ⟶ U} {v : D ⟶ V} {e : U ⟶ W} {l : V ⟶ W} {t : T ⟶ A}
    (mv : MV a b c d) (mv' : MV u v e l)
    (rt : t.Respects) (ht : T.Weighted) (hb : B.Weighted) (hc : C.Weighted)
    (hu : U.Weighted) (hv : V.Weighted) (hw : W.Weighted)
    {ft : T ⟶ T} {fb : B ⟶ B} {fc : C ⟶ C} {fu : U ⟶ U} {fv : V ⟶ V} {fw : W ⟶ W}
    (ctb : Compatible ft fb (t ≫ a)) (ctc : Compatible ft fc (t ≫ b))
    (cbu : Compatible fb fu (c ≫ u)) (cbv : Compatible fb fv (c ≫ v))
    (ccu : Compatible fc fu (d ≫ u)) (ccv : Compatible fc fv (d ≫ v))
    (cuw : Compatible fu fw e) (cvw : Compatible fv fw l)
    (i : ℤ) (hi : Bijective (t.app i)) :
    let lo := pc i (profile q fb + profile q fc - profile q ft)
    let hi := pc i (profile q fu + profile q fv)
    lo ≤ hi ∧ (Surjective (t.app (i+1)) → hi - lo ≤ pc i (profile q fw)) := by
  simp only [map_sub, map_add, pc_profile, ← specCycle_prod]
  have hd := mv'.two hu hv hw
  let α := fork a b i ∘ₗ t.app i
  let β := fork u v i ∘ₗ diff c d i
  let γ := diff e l i
  have inj : Injective α :=
    (mv.inj ((ht i).of_surjective rt hi.2) hd).comp hi.1
  have ex : Exact α β :=
    compose_exact (i := t.app i) (j := fork a b i) hi.2 (mv.splice mv' (hb i) (hc i) (hw _))
  let f₁ := (nf q ft).app i
  let f₂ := LinearMap.prodMap ((nf q fb).app i) ((nf q fc).app i)
  let f₃ := LinearMap.prodMap ((nf q fu).app i) ((nf q fv).app i)
  let f₄ := (nf q fw).app i
  have ca : α ∘ₗ f₁ = f₂ ∘ₗ α := LinearMap.ext fun x =>
    Prod.ext ((ctb.norm q).comm i x) ((ctc.norm q).comm i x)
  have cb : β ∘ₗ f₂ = f₃ ∘ₗ β := by
    apply LinearMap.ext
    intro x
    simp only [β, f₂, f₃, LinearMap.comp_apply, LinearMap.prodMap_apply, diff_apply, fork_apply, map_sub]
    exact Prod.ext (congrArg₂ (· - ·) ((cbu.norm q).comm i _) ((ccu.norm q).comm i _))
      (congrArg₂ (· - ·) ((cbv.norm q).comm i _) ((ccv.norm q).comm i _))
  have cc : γ ∘ₗ f₃ = f₄ ∘ₗ γ := by
    apply LinearMap.ext
    intro x
    simp only [γ, LinearMap.comp_apply, diff_apply, map_sub]
    exact congrArg₂ (· - ·) ((cuw.norm q).comm i _) ((cvw.norm q).comm i _)
  refine ⟨specCycle_exact_le inj ex ca cb, fun hi' => specCycle_exact₄_le inj ex ?_ ca cb cc⟩
  exact compose_exact (i := diff c d i) (j := fork u v i) (mv.surj ((ht _).of_surjective rt hi') hd) (mv'.atPair i)

end

/-! ### Projective space -/

/-- Cohomology ranks of projective space of dimension `r` (including `r = -1`). -/
def PRank (A : Coh) (r : ℤ) : Prop :=
  ∀ i : ℤ, Module.finrank ℂ (A.M i) =
    if Even i ∧ 0 ≤ i ∧ i ≤ 2*r then 1 else 0

/-- Normalized operator fixes degree 2. -/
def FixesTwo (q : ℕ) (f : A ⟶ A) : Prop := ∀ x, (nf q f).app 2 x = x

namespace PRank

lemma rank02 {r : ℤ} (p : A.PRank r) (hr : 0 < r) :
    Module.finrank ℂ (A.M 0) = 1 ∧ Module.finrank ℂ (A.M 2) = 1 := by
  simp [p 0, p 2]
  omega

lemma scalar0 {r : ℤ} (p : A.PRank r) (hr : 0 < r) (f : A ⟶ A) :
    f.app 0 = LinearMap.id ∨ f.app 0 = 0 := by
  have hp := (p.rank02 hr).1
  obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hp (f.app 0)
  have := Module.nontrivial_of_finrank_eq_succ hp
  obtain ⟨x,hx⟩ := exists_ne (0 : A.M 0)
  have he := f.map_cup (zero_add 0) x x
  simp only [hc, LinearMap.smul_apply, LinearMap.id_apply, map_smul] at he
  rw [smul_smul] at he
  have hx' : A.cup (zero_add 0) x x ≠ 0 := fun h => hx (A.reduced x h)
  by_cases hz : c = 0
  · right; simpa [hz] using hc
  left
  have : c = 1 := mul_left_cancel₀ hz
    ((smul_left_injective ℂ hx' he).symm.trans (mul_one _).symm)
  simpa [this] using hc

lemma line_trace (p : A.PRank 1) (f : A ⟶ A) :
    eTrace f = LinearMap.trace ℂ _ (f.app 0) + LinearMap.trace ℂ _ (f.app 2) := by
  unfold eTrace
  rw [finsum_eq_sum_of_support_subset _ (s := {0,2})]
  · simp
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    by_contra! h
    have : Subsingleton (A.M i) := by
      apply (Module.finrank_eq_zero_iff_of_free ℂ _).mp
      rw [p i, ite_eq_right]
      simp only [Int.even_iff]
      omega
    apply hi
    dsimp only
    rw [Subsingleton.elim (f.app i) 0, map_zero, smul_zero]

lemma fixesTwo_line {h : A.M 2} (p : A.PRank 1) (L : A.LClass 1 h) (hq : 0 < q)
    (tr : eTrace f = 1+q) : FixesTwo q f := by
  rw [p.line_trace] at tr
  obtain ⟨p0,p2⟩ := p.rank02 (by decide)
  rcases p.scalar0 (by decide) f with hu | hz
  · obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one p2 (f.app 2)
    rw [hu, hc, map_smul, LinearMap.trace_id, LinearMap.trace_id,
      p0, p2, Nat.cast_one, smul_eq_mul, mul_one] at tr
    rw [add_right_inj] at tr
    subst c
    exact fun x => nf_fix hq (by rw [hc]; rfl)
  have : f.app 2 = 0 := by
    ext y
    obtain ⟨x,rfl⟩ := L.surj (add_zero 2) (by decide) y
    rw [Hom.map_cup, hz, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  rw [hz, this, map_zero, map_zero, add_zero] at tr
  exact False.elim ((by exact_mod_cast Nat.succ_ne_zero q : (q:ℂ)+1 ≠ 0)
    ((add_comm _ _).trans tr.symm))

lemma fixesTwo_low {r : ℤ} (p : A.PRank r) (hr : r ≤ 0) (q : ℕ) (f : A ⟶ A) :
    FixesTwo q f := by
  have : Subsingleton (A.M 2) := by
    apply (Module.finrank_eq_zero_iff_of_free ℂ _).mp
    rw [p 2, ite_eq_right (by omega)]
  exact fun _ => Subsingleton.elim ..

lemma fixesTwo_of_line {r : ℤ} (p : A.PRank r) (hr : 0 < r)
    (p' : B.PRank 1) (ha : Compatible f g a) {h : A.M 2}
    (L : B.LClass 1 (a.app 2 h)) (hg : FixesTwo q g) :
    FixesTwo q f := by
  have hh : a.app 2 h ≠ 0 := by
    intro h0
    have := Module.nontrivial_of_finrank_eq_succ (p'.rank02 (by decide)).2
    obtain ⟨x,hx⟩ := exists_ne (0 : B.M 2)
    obtain ⟨y,rfl⟩ := L.surj (add_zero 2) (by decide) x
    exact hx (by simp [h0])
  obtain ⟨c,hc,_⟩ :=
    LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one (p.rank02 hr).2 ((nf q f).app 2)
  have he := (ha.norm q).comm 2 h
  rw [hc, hg, LinearMap.smul_apply, map_smul, LinearMap.id_apply] at he
  have : c = 1 := smul_left_injective ℂ hh (he.trans (one_smul ℂ _).symm)
  intro x
  simp [hc, this]

lemma normalized_id {h : A.M 2} (p : A.PRank d) (hd : 0 < d) (L : A.LClass d h)
    (hf : FixesTwo q f) (i : ℤ) :
    (nf q f).app i = LinearMap.id := by
  ext x
  rw [LinearMap.id_apply]
  obtain ⟨n,hn⟩ : ∃ n : ℕ, i ≤ n := ⟨i.toNat, by omega⟩
  induction n generalizing i with
  | zero =>
    by_cases hi : i < 0
    · have := A.low hi
      exact Subsingleton.elim ..
    have : i = 0 := by omega
    subst i
    apply L.inj (add_zero 2) (by omega)
    rw [← hf (A.cup _ h x), Hom.map_cup, hf]
  | succ n ih =>
    by_cases hi : i ≤ n
    · exact ih _ _ hi
    by_cases hi1 : i = 1
    · subst i
      have : Subsingleton (A.M 1) := (Module.finrank_eq_zero_iff_of_free ℂ _).mp (by simp [p 1])
      exact Subsingleton.elim ..
    have hs : Surjective (A.cup (show 2+(i-2)=i by omega) h) := by
      by_cases ha : (d:ℤ) < i
      · exact L.surj _ ha
      have he : Module.finrank ℂ (A.M (i-2)) = Module.finrank ℂ (A.M i) := by
        rw [p, p]
        simp only [Int.even_iff]
        split_ifs <;> omega
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp (L.inj _ (by omega))
    obtain ⟨y,rfl⟩ := hs x
    rw [Hom.map_cup, hf, ih (i-2) y (by omega)]

lemma isProj {h : A.M 2} (p : A.PRank d) (hd : 0 < d) (L : A.LClass d h)
    (hf : FixesTwo q f) :
    IsProj d (profile q f) := by
  intro i
  have : (nf q f).app i = (1 : Module.End ℂ _) := p.normalized_id hd L hf i
  rw [pc_profile, this, specCycle_one, p]
  split <;> simp

end PRank

end OAI.NumberTheory.Transcendence.Deep.Weil.Coh
