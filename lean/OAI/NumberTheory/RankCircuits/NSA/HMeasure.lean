/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.FMeasure
public import OAI.NumberTheory.RankCircuits.NSA.Real
public import OAI.NumberTheory.RankCircuits.NSA.Opack

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-!
# Hyperreal summation against internal discrete measures

All domains may be internal (not necessarily hyperfinite).
-/

@[internal] def HFinset (I : Obj) : Obj := ★(Finset I)
@[internal] def HMeasure (I : Obj) : Obj := ★(FMeasure I)
@[internal] def HDist (I : Obj) : Obj := ★(FProb I)

variable {I : Obj.{u}} {J : Obj.{v}}

namespace HFinset

instance : Membership I (HFinset I) := ⟨fun s i => ★(i ∈ s)⟩

instance : HasSubset (HFinset I) := ⟨fun s t => ∀ ⦃i⦄, i ∈ s → i ∈ t⟩

instance : EmptyCollection (HFinset I) := ⟨★(∅)⟩
instance : Singleton I (HFinset I) := ⟨fun i => ★({i})⟩

open Classical

instance : Insert I (HFinset I) := ⟨fun i s => ★(insert i s)⟩
instance : Union (HFinset I) := ⟨fun s t => ★(s ∪ t)⟩
instance : Inter (HFinset I) := ⟨fun s t => ★(s ∩ t)⟩
instance : SDiff (HFinset I) := ⟨fun s t => ★(s \ t)⟩

variable {s t : HFinset I}

theorem ext : (∀ i, i ∈ s ↔ i ∈ t) → s = t := by standardize; exact Finset.ext

@[internal] def card (s : HFinset I) : ℕˢ := ★(s.card)


@[internal] def pred (s : HFinset I) : IPred I := ★(fun i => i ∈ s)

instance (s : HFinset I) : HFinite (ISub (pred s)) := by standardize; infer_instance

@[simp] theorem mem_pred {i : I} : i ∈ pred s ↔ i ∈ s := by standardize; rfl

@[simp] theorem hcard_sub (s : HFinset I) : hcard (ISub (pred s)) = card s := by
  standardize; simp

@[internal] def product (s : HFinset I) (t : HFinset J) : HFinset (I ×ᵢ J) :=
  ★(s ×ˢ t)

@[internal] def univ (I : Obj) [h : HFinite I] : HFinset I :=
  ★(letI := h; letI := Fintype.ofFinite I; Finset.univ)

@[simp] theorem mem_univ [HFinite I] (i : I) : i ∈ univ I := by standardize; simp

@[simp] theorem card_univ [HFinite I] : card (univ I) = hcard I := by
  standardize
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]

@[simp] theorem mem_singleton {i j : I} : i ∈ ({j} : HFinset I) ↔ i = j := by standardize; simp

@[simp] theorem mem_insert {i j : I} : i ∈ insert j s ↔ i = j ∨ i ∈ s := by standardize; simp

theorem card_le [HFinite I] (s : HFinset I) : card s ≤ hcard I := by
  rw [← card_univ]
  standardize
  let := Fintype.ofFinite I
  exact Finset.card_le_card (Finset.subset_univ _)

end HFinset


namespace HMeasure

@[internal] def eval (μ : HMeasure I) (f : I ⟶ᵢ ℝˢ) : ℝˢ := ★(μ.eval f)
@[internal] def mass (μ : HMeasure I) : ℝˢ := ★(μ.mass)
@[internal] def weight (μ : HMeasure I) (i : I) : ℝˢ := ★(μ.weight i)
@[internal] def supp (μ : HMeasure I) : HFinset I := ★(μ.supp)

@[internal] def count (s : HFinset I) : HMeasure I := ★(FMeasure.count s)
@[internal] def dirac (i : I) : HMeasure I := ★(FMeasure.dirac i)

@[internal] def map (μ : HMeasure I) (g : I → J) : HMeasure J :=
  ★[g' := opack g](μ.map g')

@[internal] def bind (μ : HMeasure I) (ν : I → HMeasure J) : HMeasure J :=
  ★[ν' := opack ν](μ.bind ν')

@[internal] def prod (μ : HMeasure I) (ν : HMeasure J) : HMeasure (I ×ᵢ J) :=
  ★(μ.prod ν)

@[internal] def density (μ : HMeasure I) (w : I ⟶ᵢ ℝˢ)
    (h : ∀ i ∈ supp μ, 0 ≤ w i) : HMeasure I :=
  ★(μ.density w h)

@[internal] def normalize (μ : HMeasure I) (h : 0 < mass μ) : HDist I :=
  ★(μ.normalize h)


theorem mass_nonneg (μ : HMeasure I) : 0 ≤ mass μ := by standardize; exact μ.mass_nonneg

theorem weight_nonneg (μ : HMeasure I) (i : I) : 0 ≤ weight μ i := by
  standardize; exact μ.weight_nonneg i

theorem mem_supp {μ : HMeasure I} {i : I} : i ∈ supp μ ↔ 0 < weight μ i := by
  standardize; exact μ.mem_supp_iff_pos

theorem exists_mem_supp {μ : HMeasure I} : (∃ i, i ∈ supp μ) ↔ 0 < mass μ := by
  standardize; exact μ.supp_nonempty_iff

@[simp] theorem mass_count (s : HFinset I) : mass (count s) = HFinset.card s := by
  standardize; simp

@[simp] theorem supp_count (s : HFinset I) : supp (count s) = s := by standardize; simp

@[simp] theorem mass_dirac (i : I) : mass (dirac i) = 1 := by standardize; simp

@[simp] theorem mass_map (μ : HMeasure I) (g : I → J) : mass (map μ g) = mass μ := by
  standardize; simp

@[simp] theorem mass_prod (μ : HMeasure I) (ν : HMeasure J) :
    mass (prod μ ν) = mass μ * mass ν := by standardize; simp

end HMeasure

open HMeasure


namespace HDist

@[internal] def measure (P : HDist I) : HMeasure I := ★(P.toFMeasure)

@[simp] theorem mass_eq (P : HDist I) : mass (measure P) = 1 := by standardize; simp

theorem exists_mem (P : HDist I) : ∃ i, i ∈ supp (measure P) := by simp [exists_mem_supp]

theorem nonempty (P : HDist I) : Nonempty I :=
  ⟨(exists_mem P).choose⟩

theorem measure_inj {P Q : HDist I} : measure P = measure Q → P = Q := by
  standardize; cases P; cases Q; exact fun e => FProb.mk.injEq .. |>.mpr e

@[internal] def mk (μ : HMeasure I) (h : mass μ = 1) : HDist I := ★(⟨μ,h⟩)

@[internal] def uniform (s : HFinset I) (h : ∃ i, i ∈ s) : HDist I :=
  ★(FProb.uniform s h)

@[internal] def unif (I : Obj) [HFinite I] [Nonempty I] : HDist I :=
  uniform (HFinset.univ I) ⟨Classical.ofNonempty,HFinset.mem_univ _⟩

@[internal] def dirac (i : I) : HDist I := ★(FProb.dirac i)

@[internal] def map (P : HDist I) (g : I → J) : HDist J :=
  ★[g' := opack g](P.map g')

@[internal] def bind (P : HDist I) (Q : I → HDist J) : HDist J :=
  ★[Q' := opack Q](P.bind Q')


@[internal] def prod (P : HDist I) (Q : HDist J) : HDist (I ×ᵢ J) := ★(P.prod Q)

@[simp] theorem measure_mk (μ : HMeasure I) (h) : measure (mk μ h) = μ := by
  standardize; rfl

end HDist

/-- Hyperreal integral against a finite-support measure.
Junk unless integrand internalizable on the support (in particular, if the measure
is slim, `Legal` suffices). -/
@[internal] def heval (μ : HMeasure I) (f : I → ℝˢ) : ℝˢ :=
  eval μ (opackOn (HFinset.pred (supp μ)) f)

abbrev hsumOn (s : HFinset I) (f : I → ℝˢ) : ℝˢ := heval (count s) f

abbrev hsum [HFinite I] (f : I → ℝˢ) : ℝˢ := hsumOn (HFinset.univ I) f

abbrev hexpect (P : HDist I) (f : I → ℝˢ) : ℝˢ := heval (HDist.measure P) f

namespace HMeasure

abbrev SupportObj (μ : HMeasure I) := ISub (HFinset.pred (supp μ))

class SlimSupport (μ : HMeasure I) : Prop where
  test : Testable (SupportObj μ)

instance (priority := low) slim_of_testable (μ : HMeasure I) [Testable I] : SlimSupport μ :=
  ⟨inferInstance⟩

open Classical

@[internal] def pad (μ : HMeasure I) (g : SupportObj μ ⟶ᵢ ℝˢ) : I ⟶ᵢ ℝˢ :=
  ★(fun i => if h : i ∈ μ.supp then g ⟨i,h⟩ else 0)

theorem pad_apply (μ : HMeasure I) (g : SupportObj μ ⟶ᵢ ℝˢ) (i : I)
    (hi : i ∈ HFinset.pred (supp μ)) :
    pad μ g i = g (isub i hi) := by standardize; exact dite_eq_left hi

def padPack (μ : HMeasure I) (f : I → ℝˢ) : I ⟶ᵢ ℝˢ :=
  pad μ (ipack (fun j => f (ival j)))

theorem padPack_spec (μ : HMeasure I) [SlimSupport μ] {f : I → ℝˢ} (hf : Legal f)
    (i : I) (hi : i ∈ supp μ) : padPack μ f i = f i := by
  have := SlimSupport.test (μ := μ)
  rw [padPack,pad_apply _ _ _ (HFinset.mem_pred.mpr hi),
    ipack_apply (by legal), ival_isub]

end HMeasure

theorem Legal.on_supp (μ : HMeasure I) [SlimSupport μ] {f : I → ℝˢ} (hf : Legal f) :
    ∃ a : I ⟶ᵢ ℝˢ, ∀ i ∈ supp μ, a i = f i :=
  ⟨_,padPack_spec μ hf⟩

theorem heval_eq_eval (μ : HMeasure I) {f : I → ℝˢ} (a : I ⟶ᵢ ℝˢ)
    (ha : ∀ i ∈ supp μ, a i = f i) : heval μ f = eval μ a := by
  have t : ∀ b : I ⟶ᵢ ℝˢ, (∀ i ∈ supp μ, b i = a i) → eval μ b = eval μ a := by
    standardize
    exact fun _ => μ.congr
  apply t
  intro i hi
  rw [opackOn_spec ⟨a,fun _ h => ha _ (HFinset.mem_pred.mp h)⟩ i (HFinset.mem_pred.mpr hi),ha i hi]

@[legal] theorem plot_heval {P : Probe} {K : P → Obj} {μ : ∀ i, HMeasure (K i)}
    [∀ i, SlimSupport (μ i)] {f : ∀ i, K i → ℝˢ}
    (lK : Plot K) (lμ : Plot μ) (lf : Plot f) :
    Plot (fun i => heval (μ i) (f i)) := by
  rw [funext fun i => heval_eq_eval _ _ (padPack_spec (μ i) (lf.legal i))]
  have : ∀ i, Testable (SupportObj (μ i)) := fun _ => SlimSupport.test
  unfold padPack
  legal



section

variable (μ : HMeasure I)

theorem heval_const (c : ℝˢ) : heval μ (fun _ => c) = mass μ * c := by
  standardize; exact μ.eval_const _

@[simp] theorem heval_one : heval μ (fun _ => 1) = mass μ := by rw [heval_const,mul_one]

@[simp] theorem heval_zero : heval μ (fun _ => 0) = 0 := by rw [heval_const,mul_zero]

theorem hexpect_const (P : HDist I) (c : ℝˢ) : hexpect P (fun _ => c) = c := by
  standardize; exact P.eval_const _

section
variable [SlimSupport μ] {f g : I → ℝˢ}

theorem heval_mono_on (hf : Legal f) (hg : Legal g) :
    (∀ i ∈ supp μ, f i ≤ g i) → heval μ f ≤ heval μ g := by
  obtain ⟨a,ha⟩ := hf.on_supp μ
  obtain ⟨b,hb⟩ := hg.on_supp μ
  rw [heval_eq_eval _ a ha,heval_eq_eval _ b hb]
  intro h
  have t : ∀ i ∈ supp μ, a i ≤ b i := by
    intro i hi
    rw [ha i hi, hb i hi]
    exact h i hi
  standardize with t
  exact μ.mono_on t

theorem heval_mono (hf : Legal f) (hg : Legal g) (h : ∀ i, f i ≤ g i) :
    heval μ f ≤ heval μ g := heval_mono_on μ hf hg fun i _ => h i

theorem heval_congr (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ supp μ, f i = g i) :
    heval μ f = heval μ g :=
  (heval_mono_on μ hf hg fun i hi => (h i hi).le).antisymm
    (heval_mono_on μ hg hf fun i hi => (h i hi).ge)

theorem heval_add (hf : Legal f) (hg : Legal g) :
    heval μ (fun i => f i + g i) = heval μ f + heval μ g := by
  obtain ⟨a,ha⟩ := hf.on_supp μ
  obtain ⟨b,hb⟩ := hg.on_supp μ
  rw [← heval_congr μ (f := fun i => a i + b i) (g := fun i => f i + g i)
      (by legal) (by legal) (fun i hi => by rw [ha i hi,hb i hi]),
    ← heval_congr μ (by legal) (by legal) ha,
    ← heval_congr μ (by legal) (by legal) hb]
  standardize; exact μ.eval_add ..

theorem heval_sub (hf : Legal f) (hg : Legal g) :
    heval μ (fun i => f i - g i) = heval μ f - heval μ g := by
  obtain ⟨a,ha⟩ := hf.on_supp μ
  obtain ⟨b,hb⟩ := hg.on_supp μ
  rw [← heval_congr μ (f := fun i => a i - b i) (g := fun i => f i - g i)
      (by legal) (by legal) (fun i hi => by rw [ha i hi,hb i hi]),
    ← heval_congr μ (by legal) (by legal) ha,
    ← heval_congr μ (by legal) (by legal) hb]
  standardize; exact μ.eval_sub ..

theorem heval_mul (c : ℝˢ) (hf : Legal f) :
    heval μ (fun i => c * f i) = c * heval μ f := by
  obtain ⟨a,ha⟩ := hf.on_supp μ
  rw [← heval_congr μ (f := fun i => c * a i) (g := fun i => c * f i)
      (by legal) (by legal) (fun i hi => by rw [ha i hi]),
    ← heval_congr μ (by legal) (by legal) ha]
  standardize; exact μ.eval_mul ..


theorem heval_cs (hf : Legal f) (hg : Legal g) :
    heval μ (fun i => f i * g i) ^ 2 ≤
      heval μ (fun i => f i ^ 2) * heval μ (fun i => g i ^ 2) := by
  obtain ⟨a,ha⟩ := hf.on_supp μ
  obtain ⟨b,hb⟩ := hg.on_supp μ
  rw [← heval_congr μ (f := fun i => a i * b i) (g := fun i => f i * g i)
      (by legal) (by legal) (fun i hi => by rw [ha i hi,hb i hi]),
    ← heval_congr μ (f := fun i => a i ^ 2) (g := fun i => f i ^ 2)
      (by legal) (by legal) (fun i hi => by rw [ha i hi]),
    ← heval_congr μ (f := fun i => b i ^ 2) (g := fun i => g i ^ 2)
      (by legal) (by legal) (fun i hi => by rw [hb i hi])]
  standardize; exact μ.cs ..

end

variable [Testable I] {f : I → ℝˢ}

theorem heval_dirac (i : I) (hf : Legal f) : heval (dirac i) f = f i := by
  obtain ⟨f,rfl⟩ := hf.internal
  standardize; rfl

theorem heval_normalize (h) (hf : Legal f) :
    hexpect (normalize μ h) f = heval μ f / mass μ := by
  obtain ⟨f,rfl⟩ := hf.internal
  standardize; exact FMeasure.eval_normalize ..


variable [Testable J] {k : J → ℝˢ}

theorem heval_map {g : I → J} (hg : Legal g) (hk : Legal k) :
    heval (HMeasure.map μ g) k = heval μ (fun i => k (g i)) := by
  obtain ⟨g,rfl⟩ := hg.internal
  obtain ⟨k,rfl⟩ := hk.internal
  standardize; rfl

theorem heval_bind {ν : I → HMeasure J} (hν : Legal ν) (hk : Legal k) :
    heval (bind μ ν) k = heval μ (fun i => heval (ν i) k) := by
  obtain ⟨ν,rfl⟩ := hν.internal
  obtain ⟨k,rfl⟩ := hk.internal
  standardize; rfl

end


theorem HMeasure.supp_prod (μ : HMeasure I) (ν : HMeasure J) :
    supp (prod μ ν) = HFinset.product (supp μ) (supp ν) := by
  standardize
  classical
  ext ⟨i,j⟩
  rw [Finset.mem_product,FMeasure.mem_supp_iff,FMeasure.mem_supp_iff,FMeasure.mem_supp_iff,
    ← mul_ne_zero_iff]
  refine iff_of_eq (congrArg (· ≠ (0 : ℝ)) ?_)
  rw [FMeasure.weight,FMeasure.eval_prod, ← μ.spike]
  congr 1; funext x
  by_cases h : i = x
  · subst x; simp [FMeasure.weight]
  · simp [h]

theorem HMeasure.prod_mem {μ : HMeasure I} {ν : HMeasure J} {i : I} {j : J}
    (hi : i ∈ supp μ) (hj : j ∈ supp ν) : ipair i j ∈ supp (prod μ ν) := by
  rw [supp_prod]
  standardize with hi hj
  exact Finset.mem_product.mpr ⟨hi,hj⟩

instance slim_prod (μ : HMeasure I) (ν : HMeasure J) [SlimSupport μ] [SlimSupport ν] :
    SlimSupport (prod μ ν) := by
  have : Testable (SupportObj μ) := SlimSupport.test
  have : Testable (SupportObj ν) := SlimSupport.test
  constructor
  refine ⟨inferInstance,?_⟩
  have h : hcard (SupportObj (prod μ ν)) = hcard (SupportObj μ ×ᵢ SupportObj ν) := by
    unfold SupportObj; rw [supp_prod,HFinset.hcard_sub]
    standardize
    simp
  rw [h]
  exact Testable.card

theorem heval_prod (μ : HMeasure I) (ν : HMeasure J) [SlimSupport μ] [SlimSupport ν]
    {f : (I ×ᵢ J) → ℝˢ} (hf : Legal f) :
    heval (prod μ ν) f = heval μ (fun i => heval ν (fun j => f (ipair i j))) := by
  obtain ⟨a,ha⟩ := hf.on_supp (prod μ ν)
  rw [heval_eq_eval _ a ha, ← heval_congr μ (f:=fun i => heval ν (fun j => a (ipair i j)))
    (by legal) (by legal) (fun i hi => heval_congr ν (by legal) (by legal)
      (fun j hj => ha _ (prod_mem hi hj)))]
  standardize; rfl

theorem Legal.internal_pair [Testable (I ×ᵢ J)] {K : Obj}
    {f : I → J → K} (hf : Legal f) :
    ∃ g : (I ×ᵢ J) ⟶ᵢ K, f = fun i j => g (ipair i j) := by
  have : Legal (fun p => f (ifst p) (isnd p)) := by legal
  obtain ⟨g,h⟩ := this.internal
  exact ⟨g,by rw [← h]; simp⟩


theorem heval_comm (μ : HMeasure I) (ν : HMeasure J) [SlimSupport μ] [SlimSupport ν]
    {f : I → J → ℝˢ} (hf : Legal f) :
    heval μ (fun i => heval ν (f i)) = heval ν (fun j => heval μ (fun i => f i j)) := by

  obtain ⟨a,ha⟩ := Legal.on_supp (prod μ ν) (f:=fun p => f (ifst p) (isnd p)) (by legal)
  have h i j (hi : i ∈ supp μ) (hj : j ∈ supp ν) : a (ipair i j) = f i j :=
    by simpa using ha _ (prod_mem hi hj)
  rw [← heval_congr μ (f:=fun i => heval ν (fun j => a (ipair i j))) (by legal) (by legal)
        (fun i hi => heval_congr ν (by legal) (by legal) (fun j hj => h i j hi hj)),
      ← heval_congr ν (f:=fun j => heval μ (fun i => a (ipair i j))) (by legal) (by legal)
        (fun j hj => heval_congr μ (by legal) (by legal) (fun i hi => h i j hi hj))]
  standardize; exact μ.eval_comm ν (fun i j => a (i,j))

end OAI.NumberTheory.RankCircuits.NSA
