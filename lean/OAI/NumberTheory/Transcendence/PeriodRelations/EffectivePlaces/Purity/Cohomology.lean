module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.PeakEstimate
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.RationalClass
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Products
public import OAI.NumberTheory.Transcendence.Deep.Weil.PencilSpec
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Profiles from a cohomology theory

Work over the complex numbers. Use the cycle property of a good cohomology
theory; and weak Lefschetz with possible singular sections. Later include
proper MV.

Updating methods of `Deep.Weil.CohSpectrum`, including direct-sum
spectrum computation for Künneth. We work on `CycleClass.Coh` throughout
(the groups needn't literally be in `Type 0`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity

open CycleClass Deep.Weil.Profile SpecCycle
open Deep.Weil (Profile amp)

universe u

variable {k : Type} [Field k]

/-- Smooth projective and pure dimension. -/
structure Face (X : SchFT k) (d : ℕ) : Prop where
  sp : SP X
  dim : SmoothOfRelativeDimension d X.π

/-- Basic assumptions. -/
class FrobeniusProfile (H : Coh.{u} k ℂ) : Prop where
  law : H.Law (fun _ => True)
  strong : ∃ c t, H.Strong c t
  finite (X : SchFT k) [IsProjective X.π] (i : ℤ) : Module.Finite ℂ (H.g X i)
  neg (X : SchFT k) {i : ℤ} : i < 0 → Subsingleton (H.g X i)
  bdd (X : SchFT k) [IsProjective X.π] : ∃ b, ∀ i > b, Subsingleton (H.g X i)
  wl {X Y : SchFT k} {d} (hx : Face X d) (g : Y ⟶ X) (cut : SFT.AffineCut g)
      (i : ℤ) (hi : i < d) :
    Injective (H.pull g i) ∧ (i+1 < d → Surjective (H.pull g i))

attribute [local instance] FrobeniusProfile.finite

variable (H : Coh.{u} k ℂ) [FrobeniusProfile H]
  {X Y Z : SchFT k} {i j : ℤ} {q : ℕ}

def degrees (X : SchFT k) [IsProjective X.π] : Finset ℤ :=
  Finset.Icc 0 (FrobeniusProfile.bdd (H:=H) X).choose

lemma off [IsProjective X.π] (hi : i ∉ degrees H X) : Subsingleton (H.g X i) := by
  rw [degrees,Finset.mem_Icc] at hi
  by_cases n : i < 0
  · exact FrobeniusProfile.neg X n
  exact (FrobeniusProfile.bdd (H:=H) X).choose_spec _ (by omega)

lemma pull_id (X) (i) : H.pull (𝟙 X) i = LinearMap.id :=
  (FrobeniusProfile.law (H:=H)).pull_id trivial i
lemma pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (i) :
    H.pull (f ≫ g) i = H.pull f i ∘ₗ H.pull g i :=
  (FrobeniusProfile.law (H:=H)).pull_comp trivial trivial trivial f g i

lemma intertwine {f : X ⟶ X} {g : Y ⟶ Y} {a : X ⟶ Y} (h : f ≫ a = a ≫ g) (i) :
    H.pull a i ∘ₗ H.pull g i = H.pull f i ∘ₗ H.pull a i := by
  rw [← pull_comp, ← pull_comp,h]

lemma pull_pow (f : End X) (m : ℕ) (i) :
    H.pull (f^m) i = (H.pull f i)^m := by
  induction m with
  | zero => exact pull_id H X i
  | succ m ih =>
    rw [pow_succ',pow_succ (H.pull f i)]
    rw [← ih]
    exact pull_comp H (f^m) f i

section
variable [IsProjective X.π]

/-- Normalized profile. -/
def profile (q : ℕ) (f : X ⟶ X) : Profile :=
  ∑ i ∈ degrees H X, stamp i (eAtom (amp q i)⁻¹ * specCycle (H.pull f i))

lemma spectrum (q : ℕ) (f : X ⟶ X) (i : ℤ) :
    pc i (profile H q f) = eAtom (amp q i)⁻¹ * specCycle (H.pull f i) := by
  simp only [profile,map_sum,pc_stamp,Finset.sum_ite_eq]
  split
  · rfl
  rename_i h
  have := off H h
  rw [specCycle_subsingleton,mul_zero]

lemma spectrum_nonneg (q : ℕ) (f : X ⟶ X) (i) : 0 ≤ pc i (profile H q f) := by
  rw [spectrum]
  exact mul_nonneg (eAtom_nonneg _) (specCycle_nonneg _)

lemma spectrum_raw (q : ℕ) (f : X ⟶ X) (i) :
    eAtom (amp q i) * pc i (profile H q f) = specCycle (H.pull f i) := by
  rw [spectrum,← mul_assoc,← map_mul,mul_inv_cancel₀ (Deep.Weil.amp_ne _ _),map_one,one_mul]

lemma spectrum_zero (q : ℕ) (f : X ⟶ X) (h : Subsingleton (H.g X i)) :
    pc i (profile H q f) = 0 := by
  rw [spectrum,specCycle_subsingleton,mul_zero]

lemma spectrum_pow (hq : 0 < q) (f : End X) (m : ℕ) (i) :
    pc i (profile H (q^m) (f^m)) = powAtoms m (pc i (profile H q f)) := by
  rw [spectrum,spectrum,pull_pow,Deep.Weil.amp_pow hq,specCycle_pow,map_mul,powAtoms_eAtom,
    inv_pow]

lemma count_profile (q : ℕ) (f : End X) (m : ℕ)
    (I : Finset ℤ) (hi : ∀ i ∉ I, Subsingleton (H.g X i)) :
    count q m (profile H q f) =
      ∑ i ∈ I, (i.negOnePow : ℤ) • LinearMap.trace ℂ _ (H.pull (f^m) i) := by
  rw [count_def,euler_sum _ I (fun i h => spectrum_zero _ _ _ (hi i h)),map_sum]
  simp only [map_zsmul,spectrum_raw,moment_specCycle,pull_pow]

lemma spectrum_le [IsProjective Y.π] (q : ℕ)
    {f : X ⟶ X} {g : Y ⟶ Y} {a : X ⟶ Y} (h : f ≫ a = a ≫ g)
    (inj : Injective (H.pull a i)) :
    pc i (profile H q g) ≤ pc i (profile H q f) := by
  rw [spectrum,spectrum]
  exact mul_le_mul_of_nonneg_left
    (specCycle_le_of_injective inj (intertwine H h i)) (eAtom_nonneg _)

lemma spectrum_eq [IsProjective Y.π] (q : ℕ)
    {f : X ⟶ X} {g : Y ⟶ Y} {a : X ⟶ Y} (h : f ≫ a = a ≫ g)
    (bij : Bijective (H.pull a i)) :
    pc i (profile H q g) = pc i (profile H q f) := by
  rw [spectrum,spectrum,specCycle_of_bijective bij (intertwine H h i)]

lemma profile_sum {ι : Type} [Fintype ι] {Y : ι → SchFT k} [∀ j, IsProjective (Y j).π]
    (q : ℕ) (f : X ⟶ X) (g : ∀ j, Y j ⟶ Y j)
    (s : ∀ j, Y j ⟶ X) (hf : ∀ j, g j ≫ s j = s j ≫ f)
    (h : ∀ i, Bijective (fun x => fun j => H.pull (s j) i x)) :
    profile H q f = ∑ j,profile H q (g j) := by
  apply pc_ext; intro i
  simp only [map_sum,spectrum, ← Finset.mul_sum, ← specCycle_pi]
  congr 1
  apply specCycle_of_bijective (i := LinearMap.pi (fun j => H.pull (s j) i)) (h i)
  ext x j
  exact DFunLike.congr_fun (intertwine H (hf j) i) x

end

lemma Face.prod {d e} (hx : Face X d) (hy : Face Y e) : Face (X.prod Y) (d+e) :=
  ⟨hx.sp.prod hy.sp,dim_prod hx.dim hy.dim⟩

open SFT
open scoped TensorProduct

/-- Exterior on product. -/
def extCup {n} (h : i+j=n) (x : H.g X i) (y : H.g Y j) : H.g (X.prod Y) n :=
  H.cup _ h (H.pull (fst X Y) i x) (H.pull (snd X Y) j y)

omit [FrobeniusProfile H] in
lemma ext_incl {n} (h : i+j=n) (x : H.g X i) (y : H.g Y j) :
    H.incl _ _ (extCup H h x y) =
      H.cross (fst X Y) (snd X Y) (H.incl X _ x ⊗ₜ H.incl Y _ y) := by
  rw [extCup,H.incl_cup,H.cross_tmul,H.pullTotal_incl,H.pullTotal_incl]

lemma pull_ext {n} {X' Y'} (h : i+j=n) (x : H.g X i) (y : H.g Y j)
    (f : X' ⟶ X) (g : Y' ⟶ Y) :
    H.pull (prodMap f g) n (extCup H h x y) =
      extCup H h (H.pull f i x) (H.pull g j y) := by
  unfold extCup
  rw [FrobeniusProfile.law.pull_cup trivial trivial]
  simp only [← LinearMap.comp_apply,← pull_comp]
  rw [prodMap_fst,prodMap_snd]

lemma cross_bij (hx : SP X) (hy : SP Y) :
    Bijective (H.cross (fst X Y) (snd X Y)) := by
  obtain ⟨_,_,g⟩ := FrobeniusProfile.strong (H:=H)
  exact g.kunneth hx hy _ _ (prod_pb X Y)

/-- Exterior generation in any degree (as an additive monoid). -/
lemma ext_ind (hx : SP X) (hy : SP Y) {n} (P : H.g (X.prod Y) n → Prop)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (ext : ∀ i x y, P (extCup H (show i+(n-i)=n by omega) x y)) (z) :
    P z := by
  obtain ⟨t,e⟩ := (cross_bij H hx hy).surjective (H.incl _ _ z)
  rw [← H.proj_incl _ z, ← e]
  clear e
  induction t using TensorProduct.inductionOn with
  | add _ _ a b => rw [map_add,map_add]; exact add _ _ a b
  | tmul x y =>
    rw [H.cross_tmul]
    induction x using Coh.Total.induction with
    | zero => simpa using zero
    | add _ _ a b => rw [map_add,add_mul,map_add]; exact add _ _ a b
    | incl i x =>
      rw [H.pullTotal_incl,H.proj_incl_mul _ (show i+(n-i)=n by omega),H.proj_pullTotal]
      exact ext _ _ _

def push (X Y : SchFT k) (n i : ℤ) :
    (H.g X i ⊗[ℂ] H.g Y (n-i)) →ₗ[ℂ] H.g (X.prod Y) n :=
  TensorProduct.lift ((H.cup _ (by omega)).compl₁₂
    (H.pull (fst X Y) i) (H.pull (snd X Y) _))

omit [FrobeniusProfile H] in
lemma push_tmul {n} (x : H.g X i) (y : H.g Y (n-i)) :
    push H X Y n i (x ⊗ₜ y) = extCup H (by omega) x y :=
  rfl

def slot (hx : SP X) (hy : SP Y) (n i : ℤ) :
    H.g (X.prod Y) n →ₗ[ℂ] (H.g X i ⊗[ℂ] H.g Y (n-i)) :=
  TensorProduct.map (H.proj _ _) (H.proj _ _) ∘ₗ
    (LinearEquiv.ofBijective _ (cross_bij H hx hy)).symm.toLinearMap ∘ₗ H.incl _ _

lemma slot_ext (hx : SP X) (hy : SP Y) {n} (x : H.g X i) (y : H.g Y (n-i)) :
    slot H hx hy n i (extCup H (by omega) x y) = x ⊗ₜ y := by
  rw [slot,LinearMap.comp_apply,LinearMap.comp_apply,ext_incl,LinearEquiv.coe_coe,
    LinearEquiv.ofBijective_symm_apply_apply,TensorProduct.map_tmul,H.proj_incl,H.proj_incl]

lemma slot_ext_ne (hx : SP X) (hy : SP Y) {n l} (h : i+j=n) (hne : i ≠ l)
    (x : H.g X i) (y : H.g Y j) :
    slot H hx hy n l (extCup H h x y) = 0 := by
  rw [slot,LinearMap.comp_apply,LinearMap.comp_apply,ext_incl,LinearEquiv.coe_coe,
    LinearEquiv.ofBijective_symm_apply_apply,TensorProduct.map_tmul,H.proj_incl_ne _ hne,
    TensorProduct.zero_tmul]

lemma sum_slot [IsProjective X.π] (hx : SP X) (hy : SP Y) (n : ℤ) (x) :
    ∑ i ∈ degrees H X, push H X Y n i (slot H hx hy n i x) = x := by
  refine ext_ind H hx hy
    (fun x => ∑ i ∈ degrees H X, push H X Y n i (slot H hx hy n i x) = x) ?_ ?_ ?_ x
  · simp
  · intro x y hx hy
    simp only [map_add,Finset.sum_add_distrib,hx,hy]
  · intro i x y
    rw [Finset.sum_eq_single i]
    · rw [slot_ext,push_tmul]
    · intro j _ ne; rw [slot_ext_ne _ _ _ _ ne.symm,map_zero]
    · intro h
      have := off H h
      rw [slot_ext,Subsingleton.elim x 0, TensorProduct.zero_tmul,map_zero]

lemma slot_pull {X' Y'} (hx : SP X) (hy : SP Y) (hx' : SP X') (hy' : SP Y')
    (f : X' ⟶ X) (g : Y' ⟶ Y) (n i : ℤ) (z) :
    slot H hx' hy' n i (H.pull (prodMap f g) n z) =
      TensorProduct.map (H.pull f _) (H.pull g _) (slot H hx hy n i z) := by
  revert z
  refine ext_ind H hx hy _ ?_ ?_ ?_
  · simp
  · intro x y hx hy
    simp only [map_add,hx,hy]
  intro j x y
  rw [pull_ext]
  by_cases ne : j = i
  · subst j; rw [slot_ext,slot_ext,TensorProduct.map_tmul]
  · rw [slot_ext_ne _ _ _ _ ne,slot_ext_ne _ _ _ _ ne,map_zero]

lemma product_spec [IsProjective X.π] [IsProjective Y.π] [IsProjective (X.prod Y).π]
    (hx : SP X) (hy : SP Y) (f : X ⟶ X) (g : Y ⟶ Y) (n : ℤ) :
    specCycle (H.pull (prodMap f g) n) =
      ∑ i ∈ degrees H X, specCycle (H.pull f i) * specCycle (H.pull g (n-i)) := by
  simp only [← specCycle_tensor]
  refine specCycle_sum _ _ (push H X Y n) (slot H hx hy n) ?_ ?_ ?_
  · ext x; rw [LinearMap.sum_apply]; exact sum_slot H hx hy n x
  · intro i _
    exact TensorProduct.ext' (fun x y => slot_ext H hx hy x y)
  · intro i _
    refine TensorProduct.ext' (fun x y => ?_)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,TensorProduct.map_tmul,
      push_tmul,push_tmul,pull_ext]

lemma profile_mul [IsProjective X.π] [IsProjective Y.π] [IsProjective (X.prod Y).π]
    (hx : SP X) (hy : SP Y) (q : ℕ) (f : X ⟶ X) (g : Y ⟶ Y) :
    profile H q (prodMap f g) = profile H q f * profile H q g := by
  apply pc_ext
  intro n
  have inc : (profile H q f).coeff.support ⊆ degrees H X := by
    intro i hi
    by_contra hn
    exact Finsupp.mem_support_iff.mp hi (spectrum_zero H q f (off H hn))
  rw [spectrum,product_spec H hx hy,Finset.mul_sum,pc_mul,Finset.sum_subset inc]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have a : amp q n = amp q i * amp q (n-i) := by
      rw [← Deep.Weil.amp_add, add_sub_cancel]
    rw [spectrum,spectrum,a,mul_inv,map_mul,mul_mul_mul_comm]
  · intro i _ h
    rw [show pc i (profile H q f) = 0 from Finsupp.notMem_support_iff.mp h,zero_mul]

def reverse (X Y : SchFT k) :
    (X.prod Y).prod X ⟶ (X.prod Y).prod X :=
  pair (pair (snd _ _) (fst _ _ ≫ snd _ _)) (fst _ _ ≫ fst _ _)

lemma reverse_sq (X Y : SchFT k) : reverse X Y ≫ reverse X Y = 𝟙 _ := by
  unfold reverse; exact prod_ext (prod_ext (by simp) (by simp)) (by simp)

lemma rotate (hx : SP X) (hy : SP Y) {l m n u : ℤ}
    (h : i+j=m) (e : m+u=n) (hne : j+u ≠ l)
    (x : H.g X i) (y : H.g Y j) (z : H.g X u) :
    slot H (hx.prod hy) hx n l (H.pull (reverse X Y) n
      (extCup H e (extCup H h x y) z)) = 0 := by
  unfold extCup
  rw [FrobeniusProfile.law.pull_cup trivial trivial,FrobeniusProfile.law.pull_cup trivial trivial,
    FrobeniusProfile.law.pull_cup trivial trivial,H.assoc _ h (show j+u=j+u from rfl) e]
  have pc {A B C : SchFT k} (f : A ⟶ B) (g : B ⟶ C) (i) (x) :
      H.pull (f ≫ g) i x = H.pull f i (H.pull g i x) := by rw [pull_comp]; rfl
  rw [← pc,← pc,← pc,← pc,← pc,reverse,pair_fst,pair_fst,pair_snd,pair_snd,
    pc,pc, ← FrobeniusProfile.law.pull_cup trivial trivial,H.comm,map_zsmul]
  rw [← extCup,slot_ext_ne _ _ _ _ hne,smul_zero]

/-- Low degrees jointly detected by the two arms. -/
lemma joint (hx : SP X) (hy : SP Y) (hz : SP Z)
    (van : ∀ i > 2, Subsingleton (H.g Y i)) (d : ℤ) (a : Z ⟶ X.prod Y)
    (wl : ∀ i ≤ d, Injective (H.pull a i)) {n : ℤ} (hn : n ≤ 2*d-1)
    (s : H.g ((X.prod Y).prod X) n)
    (zero : H.pull (prodMap a (𝟙 X)) n s = 0)
    (zero' : H.pull (prodMap a (𝟙 X) ≫ reverse X Y) n s = 0) :
    s = 0 := by
  have low (l) (hl : l ≤ d) (x) (hx' : H.pull (prodMap a (𝟙 X)) n x = 0) :
      slot H (hx.prod hy) hx n l x = 0 := by
    have e := (slot_pull H (hx.prod hy) hx hz hx a (𝟙 X) n l x).symm
    rw [hx',map_zero,pull_id] at e
    apply Module.Flat.rTensor_preserves_injective_linearMap _ (wl l hl)
    rw [map_zero]
    exact e
  have := (hx.prod hy).2
  suffices h : H.pull (reverse X Y) n s = 0 by
    have e := pull_comp H (reverse X Y) (reverse X Y) n
    rw [reverse_sq,pull_id] at e
    rw [← LinearMap.id_apply (R:=ℂ) s,e,LinearMap.comp_apply,h,map_zero]
  rw [pull_comp,LinearMap.comp_apply] at zero'
  rw [← sum_slot H (hx.prod hy) hx n (H.pull (reverse X Y) n s)]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : l ≤ d
  · rw [low _ hl _ zero',map_zero]
  have e : slot H (hx.prod hy) hx n l (H.pull (reverse X Y) n s) = 0 := by
    rw [← sum_slot H (hx.prod hy) hx n s,map_sum,map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m ≤ d
    · rw [low _ hm _ zero,map_zero,map_zero,map_zero]
    generalize slot H (hx.prod hy) hx n m s = t
    induction t using TensorProduct.inductionOn with
    | add _ _ a b => simp only [map_add,a,b,zero_add]
    | tmul u v =>
      revert u
      refine ext_ind H hx hy _ ?_ ?_ ?_
      · simp
      · intro x y a b
        simp only [TensorProduct.add_tmul,map_add,a,b,zero_add]
      intro j x y
      rw [push_tmul]
      by_cases high : 2 < m-j
      · have := van _ high
        rw [Subsingleton.elim y 0]
        simp [extCup]
      exact rotate H hx hy _ _ (by omega) x y v
  rw [e,map_zero]

end OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity
