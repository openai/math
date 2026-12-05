module

public import OAI.Yamabe.Manifolds.Space.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-! Smoothness of vector space and ring operations. -/

public section
noncomputable section
namespace Yamabe.Manifolds

variable {X : Type*} [TopologicalSpace X] [Space X] {n : ℕ∞} {s : Set X} {x : X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → E}

theorem SmoothWithin.post_cd (hf : SmoothWithin n f s x) (p : E → F) (hp : ContDiff ℝ n p) :
    SmoothWithin n (fun x => p (f x)) s x :=
  ((smooth_iff.mpr hp) _).comp_smoothWithin hf

theorem SmoothAt.post_cd (hf : SmoothAt n f x) (p : E → F) (hp : ContDiff ℝ n p) :
    SmoothAt n (fun x => p (f x)) x :=
  SmoothWithin.post_cd hf p hp

theorem SmoothOn.post_cd (hf : SmoothOn n f s) (p : E → F) (hp : ContDiff ℝ n p) :
    SmoothOn n (fun x => p (f x)) s :=
  fun x hx => SmoothWithin.post_cd (hf x hx) p hp

theorem Smooth.post_cd (hf : Smooth n f) (p : E → F) (hp : ContDiff ℝ n p) :
    Smooth n (fun x => p (f x)) :=
  fun x => SmoothWithin.post_cd (hf x) p hp

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : X → F}

theorem SmoothWithin.post₂_cd (hf : SmoothWithin n f s x) (hg : SmoothWithin n g s x)
    (p : E → F → G) (hp : ContDiff ℝ n (fun z : E × F => p z.1 z.2)) :
    SmoothWithin n (fun x => p (f x) (g x)) s x :=
  (hf.prodMk hg).post_cd _ hp

theorem SmoothAt.post₂_cd (hf : SmoothAt n f x) (hg : SmoothAt n g x) (p : E → F → G)
    (hp : ContDiff ℝ n (fun z : E × F => p z.1 z.2)) :
    SmoothAt n (fun x => p (f x) (g x)) x :=
  SmoothWithin.post₂_cd hf hg p hp

theorem SmoothOn.post₂_cd (hf : SmoothOn n f s) (hg : SmoothOn n g s) (p : E → F → G)
    (hp : ContDiff ℝ n (fun z : E × F => p z.1 z.2)) :
    SmoothOn n (fun x => p (f x) (g x)) s :=
  fun x hx => SmoothWithin.post₂_cd (hf x hx) (hg x hx) p hp

theorem Smooth.post₂_cd (hf : Smooth n f) (hg : Smooth n g) (p : E → F → G)
    (hp : ContDiff ℝ n (fun z : E × F => p z.1 z.2)) :
    Smooth n (fun x => p (f x) (g x)) :=
  fun x => SmoothWithin.post₂_cd (hf x) (hg x) p hp

end

section

variable {f g : X → E}

@[jet]
theorem SmoothWithin.add (hf : SmoothWithin n f s x) (hg : SmoothWithin n g s x) :
    SmoothWithin n (fun x => f x + g x) s x :=
  hf.post₂_cd hg (· + ·) (contDiff_fst.add contDiff_snd)

theorem SmoothAt.add (hf : SmoothAt n f x) (hg : SmoothAt n g x) :
    SmoothAt n (fun x => f x + g x) x :=
  SmoothWithin.add hf hg

theorem SmoothOn.add (hf : SmoothOn n f s) (hg : SmoothOn n g s) :
    SmoothOn n (fun x => f x + g x) s :=
  fun x hx => SmoothWithin.add (hf x hx) (hg x hx)

theorem Smooth.add (hf : Smooth n f) (hg : Smooth n g) :
    Smooth n (fun x => f x + g x) :=
  fun x => SmoothWithin.add (hf x) (hg x)

@[jet]
theorem SmoothWithin.sub (hf : SmoothWithin n f s x) (hg : SmoothWithin n g s x) :
    SmoothWithin n (fun x => f x - g x) s x :=
  hf.post₂_cd hg (· - ·) (contDiff_fst.sub contDiff_snd)

theorem SmoothAt.sub (hf : SmoothAt n f x) (hg : SmoothAt n g x) :
    SmoothAt n (fun x => f x - g x) x :=
  SmoothWithin.sub hf hg

theorem SmoothOn.sub (hf : SmoothOn n f s) (hg : SmoothOn n g s) :
    SmoothOn n (fun x => f x - g x) s :=
  fun x hx => SmoothWithin.sub (hf x hx) (hg x hx)

theorem Smooth.sub (hf : Smooth n f) (hg : Smooth n g) :
    Smooth n (fun x => f x - g x) :=
  fun x => SmoothWithin.sub (hf x) (hg x)

@[jet]
theorem SmoothWithin.neg (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun x => -f x) s x :=
  hf.post_cd (-·) contDiff_id.neg

theorem SmoothAt.neg (hf : SmoothAt n f x) :
    SmoothAt n (fun x => -f x) x :=
  SmoothWithin.neg hf

theorem SmoothOn.neg (hf : SmoothOn n f s) :
    SmoothOn n (fun x => -f x) s :=
  fun x hx => SmoothWithin.neg (hf x hx)

theorem Smooth.neg (hf : Smooth n f) :
    Smooth n (fun x => -f x) :=
  fun x => SmoothWithin.neg (hf x)

end

section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {a b : X → A}

@[jet]
theorem SmoothWithin.mul (ha : SmoothWithin n a s x) (hb : SmoothWithin n b s x) :
    SmoothWithin n (fun x => a x * b x) s x :=
  ha.post₂_cd hb (· * ·) (contDiff_fst.mul contDiff_snd)

theorem SmoothAt.mul (ha : SmoothAt n a x) (hb : SmoothAt n b x) :
    SmoothAt n (fun x => a x * b x) x :=
  SmoothWithin.mul ha hb

theorem SmoothOn.mul (ha : SmoothOn n a s) (hb : SmoothOn n b s) :
    SmoothOn n (fun x => a x * b x) s :=
  fun x hx => SmoothWithin.mul (ha x hx) (hb x hx)

theorem Smooth.mul (ha : Smooth n a) (hb : Smooth n b) :
    Smooth n (fun x => a x * b x) :=
  fun x => SmoothWithin.mul (ha x) (hb x)

@[jet]
theorem SmoothWithin.pow (ha : SmoothWithin n a s x) (m : ℕ) :
    SmoothWithin n (fun x => a x ^ m) s x :=
  ha.post_cd (· ^ m) (contDiff_id.pow _)

theorem SmoothAt.pow (ha : SmoothAt n a x) (m : ℕ) :
    SmoothAt n (fun x => a x ^ m) x :=
  SmoothWithin.pow ha m

theorem SmoothOn.pow (ha : SmoothOn n a s) (m : ℕ) :
    SmoothOn n (fun x => a x ^ m) s :=
  fun x hx => SmoothWithin.pow (ha x hx) m

theorem Smooth.pow (ha : Smooth n a) (m : ℕ) :
    Smooth n (fun x => a x ^ m) :=
  fun x => SmoothWithin.pow (ha x) m

variable [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E] {f : X → E}

@[jet]
theorem SmoothWithin.smul (ha : SmoothWithin n a s x) (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun x => a x • f x) s x :=
  ha.post₂_cd hf (· • ·) (contDiff_fst.smul contDiff_snd)

theorem SmoothAt.smul (ha : SmoothAt n a x) (hf : SmoothAt n f x) :
    SmoothAt n (fun x => a x • f x) x :=
  SmoothWithin.smul ha hf

theorem SmoothOn.smul (ha : SmoothOn n a s) (hf : SmoothOn n f s) :
    SmoothOn n (fun x => a x • f x) s :=
  fun x hx => SmoothWithin.smul (ha x hx) (hf x hx)

theorem Smooth.smul (ha : Smooth n a) (hf : Smooth n f) :
    Smooth n (fun x => a x • f x) :=
  fun x => SmoothWithin.smul (ha x) (hf x)

theorem SmoothWithin.smul_const (ha : SmoothWithin n a s x) (v : E) :
    SmoothWithin n (fun x => a x • v) s x :=
  ha.smul smoothWithin_const

theorem SmoothAt.smul_const (ha : SmoothAt n a x) (v : E) :
    SmoothAt n (fun x => a x • v) x :=
  SmoothWithin.smul_const ha v

theorem SmoothOn.smul_const (ha : SmoothOn n a s) (v : E) :
    SmoothOn n (fun x => a x • v) s :=
  fun x hx => SmoothWithin.smul_const (ha x hx) v

theorem Smooth.smul_const (ha : Smooth n a) (v : E) :
    Smooth n (fun x => a x • v) :=
  fun x => SmoothWithin.smul_const (ha x) v

end

section

variable {R : Type*} [DistribSMul R E] [SMulCommClass ℝ R E] [ContinuousConstSMul R E] {f : X → E}

@[jet]
theorem SmoothWithin.const_smul (c : R) (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun x => c • f x) s x :=
  hf.post_cd (c • ·) (contDiff_id.const_smul _)

theorem SmoothAt.const_smul (c : R) (hf : SmoothAt n f x) :
    SmoothAt n (fun x => c • f x) x :=
  SmoothWithin.const_smul c hf

theorem SmoothOn.const_smul (c : R) (hf : SmoothOn n f s) :
    SmoothOn n (fun x => c • f x) s :=
  fun x hx => SmoothWithin.const_smul c (hf x hx)

theorem Smooth.const_smul (c : R) (hf : Smooth n f) :
    Smooth n (fun x => c • f x) :=
  fun x => SmoothWithin.const_smul c (hf x)

end

section

variable {A : Type*} [NormedField A] [NormedAlgebra ℝ A] {f g : X → A}

@[jet]
theorem SmoothWithin.inv (hf : SmoothWithin n f s x) (h : f x ≠ 0) :
    SmoothWithin n (fun x => (f x)⁻¹) s x :=
  by
    have h' : SmoothAt n (fun y : A => y⁻¹) (f x) :=
      .of_contDiffOn (fun _ hy => (contDiffAt_inv ℝ hy).contDiffWithinAt)
        (isOpen_ne.mem_nhds h)
    exact h'.comp_smoothWithin hf

theorem SmoothAt.inv (hf : SmoothAt n f x) (h : f x ≠ 0) :
    SmoothAt n (fun x => (f x)⁻¹) x :=
  SmoothWithin.inv hf h

theorem SmoothOn.inv (hf : SmoothOn n f s) (h : ∀ x ∈ s, f x ≠ 0) :
    SmoothOn n (fun x => (f x)⁻¹) s :=
  fun x hx => SmoothWithin.inv (hf x hx) (h x hx)

theorem Smooth.inv (hf : Smooth n f) (h : ∀ x, f x ≠ 0) :
    Smooth n (fun x => (f x)⁻¹) :=
  fun x => SmoothWithin.inv (hf x) (h x)

@[jet]
theorem SmoothWithin.div (hf : SmoothWithin n f s x) (hg : SmoothWithin n g s x) (h : g x ≠ 0) :
    SmoothWithin n (fun x => f x / g x) s x :=
  by simp only [div_eq_mul_inv]; exact hf.mul (hg.inv h)

theorem SmoothAt.div (hf : SmoothAt n f x) (hg : SmoothAt n g x) (h : g x ≠ 0) :
    SmoothAt n (fun x => f x / g x) x :=
  SmoothWithin.div hf hg h

theorem SmoothOn.div (hf : SmoothOn n f s) (hg : SmoothOn n g s) (h : ∀ x ∈ s, g x ≠ 0) :
    SmoothOn n (fun x => f x / g x) s :=
  fun x hx => SmoothWithin.div (hf x hx) (hg x hx) (h x hx)

theorem Smooth.div (hf : Smooth n f) (hg : Smooth n g) (h : ∀ x, g x ≠ 0) :
    Smooth n (fun x => f x / g x) :=
  fun x => SmoothWithin.div (hf x) (hg x) (h x)

@[jet high]
theorem SmoothWithin.div_const (hf : SmoothWithin n f s x) (c : A) :
    SmoothWithin n (fun x => f x / c) s x :=
  by simp only [div_eq_mul_inv]; exact hf.mul smoothWithin_const

theorem SmoothAt.div_const (hf : SmoothAt n f x) (c : A) :
    SmoothAt n (fun x => f x / c) x :=
  SmoothWithin.div_const hf c

theorem SmoothOn.div_const (hf : SmoothOn n f s) (c : A) :
    SmoothOn n (fun x => f x / c) s :=
  fun x hx => SmoothWithin.div_const (hf x hx) c

theorem Smooth.div_const (hf : Smooth n f) (c : A) :
    Smooth n (fun x => f x / c) :=
  fun x => SmoothWithin.div_const (hf x) c

end

section

variable {ι : Type*} {t : Finset ι} {f : ι → X → E}

@[jet]
theorem SmoothWithin.sum (h : ∀ i ∈ t, SmoothWithin n (f i) s x) :
    SmoothWithin n (fun x => ∑ i ∈ t, f i x) s x :=
  by
    classical
    induction t using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact smoothWithin_const
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self ..)).add <|
        ih (fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem SmoothAt.sum (h : ∀ i ∈ t, SmoothAt n (f i) x) :
    SmoothAt n (fun x => ∑ i ∈ t, f i x) x :=
  SmoothWithin.sum (fun i hi => h i hi)

theorem SmoothOn.sum (h : ∀ i ∈ t, SmoothOn n (f i) s) :
    SmoothOn n (fun x => ∑ i ∈ t, f i x) s :=
  fun x hx => SmoothWithin.sum (fun i hi => h i hi x hx)

theorem Smooth.sum (h : ∀ i ∈ t, Smooth n (f i)) :
    Smooth n (fun x => ∑ i ∈ t, f i x) :=
  fun x => SmoothWithin.sum (fun i hi => h i hi x)

end

section

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
variable {ι : Type*} {t : Finset ι} {f : ι → X → A}

@[jet]
theorem SmoothWithin.prod (h : ∀ i ∈ t, SmoothWithin n (f i) s x) :
    SmoothWithin n (fun x => ∏ i ∈ t, f i x) s x :=
  by
    classical
    induction t using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty]
      exact smoothWithin_const
    | @insert i t hi ih =>
      simp only [Finset.prod_insert hi]
      exact (h i (Finset.mem_insert_self ..)).mul <|
        ih (fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem SmoothAt.prod (h : ∀ i ∈ t, SmoothAt n (f i) x) :
    SmoothAt n (fun x => ∏ i ∈ t, f i x) x :=
  SmoothWithin.prod (fun i hi => h i hi)

theorem SmoothOn.prod (h : ∀ i ∈ t, SmoothOn n (f i) s) :
    SmoothOn n (fun x => ∏ i ∈ t, f i x) s :=
  fun x hx => SmoothWithin.prod (fun i hi => h i hi x hx)

theorem Smooth.prod (h : ∀ i ∈ t, Smooth n (f i)) :
    Smooth n (fun x => ∏ i ∈ t, f i x) :=
  fun x => SmoothWithin.prod (fun i hi => h i hi x)

end

end Yamabe.Manifolds

end

end

end OAI
