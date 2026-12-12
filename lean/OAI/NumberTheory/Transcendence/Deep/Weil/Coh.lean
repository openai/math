module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.CupOp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.DirectSum.Module

/-!
# Algebra package for the Weil proof

`Coh` wraps the properties of a single Betti cohomology algebra needed in the
proof. Coefficients are the complex numbers. The grading is cohomological.
For duality we use a functional on top degree, not imposing normalization
or any naturality for it. We need not track the unit either.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open Function (Injective Surjective Bijective Exact)

namespace OAI.NumberTheory.Transcendence.Deep.Weil

structure Coh where
  M : ℤ → Type
  [group (i : ℤ) : AddCommGroup (M i)]
  [scalar (i : ℤ) : Module ℂ (M i)]
  [finite (i : ℤ) : Module.Finite ℂ (M i)]
  cup {i j k : ℤ} (h : i+j=k) : M i →ₗ[ℂ] M j →ₗ[ℂ] M k
  comm {i j k : ℤ} (h : i+j=k) (x : M i) (y : M j) :
    cup h x y = ((i*j).negOnePow : ℤ) • cup (by omega) y x
  assoc {i j k s t n : ℤ} (h : i+j=s) (g : j+k=t) (e : s+k=n)
      (x : M i) (y : M j) (z : M k) :
    cup e (cup h x y) z = cup (by omega) x (cup g y z)
  reduced (x : M 0) : cup rfl x x = 0 → x = 0
  low {i : ℤ} : i < 0 → Subsingleton (M i)
  /-- Auxiliary endomorphism; it serves as a weight operator on Betti
  cohomology, and will only be needed for Mayer–Vietoris. -/
  weight (i : ℤ) : M i →+ M i
  bounded : ∃ d : ℤ, ∀ i > d, Subsingleton (M i)

namespace Coh

attribute [instance] group scalar finite

structure Hom (A B : Coh) where
  app (i : ℤ) : A.M i →ₗ[ℂ] B.M i
  map_cup {i j k : ℤ} (h : i+j=k) (x : A.M i) (y : A.M j) :
    app k (A.cup h x y) = B.cup h (app i x) (app j y)

variable {A B C D : Coh} {i j k : ℤ}

instance : Category Coh where
  Hom := Hom
  id _ := ⟨fun _ => LinearMap.id, fun _ _ _ => rfl⟩
  comp f g := ⟨fun i => g.app i ∘ₗ f.app i, by
    intro _ _ _ h x y
    simp only [LinearMap.comp_apply, Hom.map_cup]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] lemma Hom.ext {f g : A ⟶ B} (h : ∀ i, f.app i = g.app i) : f = g := by
  cases f; cases g; cases funext h; rfl

attribute [simp] Hom.map_cup

@[simp] lemma id_app (A : Coh) (i : ℤ) : Hom.app (𝟙 A) i = LinearMap.id := rfl

@[simp] lemma comp_app (f : A ⟶ B) (g : B ⟶ C) (i : ℤ) :
    (f ≫ g).app i = g.app i ∘ₗ f.app i := rfl

lemma comm_even (he : Even i) (h : i+j=k) (x : A.M i) (y : A.M j) :
    A.cup h x y = A.cup (by omega) y x := by
  rw [A.comm h, Int.negOnePow_even _ (he.mul_right _), Units.val_one, one_smul]

lemma rassoc {s t n : ℤ} (h : i+j=s) (g : j+k=t) (e : i+t=n)
    (x : A.M i) (y : A.M j) (z : A.M k) :
    A.cup e x (A.cup g y z) = A.cup (by omega) (A.cup h x y) z :=
  (A.assoc h g _ x y z).symm

/-- Finite set supporting all nontrivial degrees. -/
def degrees (A : Coh) : Finset ℤ := Finset.Icc 0 A.bounded.choose

lemma vanishes {i : ℤ} (hi : i ∉ A.degrees) : Subsingleton (A.M i) := by
  rw [degrees, Finset.mem_Icc] at hi
  by_cases h : i < 0
  · exact A.low h
  exact A.bounded.choose_spec i (by omega)

/-! ### Duality -/

structure Orient (A : Coh) (n : ℤ) where
  vol : A.M n →ₗ[ℂ] ℂ
  perfect {i j : ℤ} (h : i+j=n) : Bijective (((A.cup h).flip).compr₂ vol)

def PD (A : Coh) (n : ℤ) : Prop := Nonempty (Orient A n)

namespace Orient

variable {n : ℤ} (o : Orient A n)

lemma right (h : i+j=n) (f : A.M i →ₗ[ℂ] ℂ) :
    ∃ y, ∀ x, o.vol (A.cup h x y) = f x := by
  obtain ⟨y, hy⟩ := (o.perfect h).2 f
  exact ⟨y, DFunLike.congr_fun hy⟩

lemma ext (h : i+j=n) {x y : A.M j}
    (he : ∀ z, o.vol (A.cup h z x) = o.vol (A.cup h z y)) :
    x = y :=
  (o.perfect h).1 (LinearMap.ext he)

lemma zero (h : i+j=n) {x : A.M j}
    (he : ∀ z, o.vol (A.cup h z x) = 0) :
    x = 0 :=
  o.ext h fun z => by simp [he]

end Orient

namespace PD

variable {n : ℤ} (hA : A.PD n)
include hA

lemma eq_zero (h : i+j=n) {x : A.M j} (he : ∀ z, A.cup h z x = 0) : x = 0 := by
  obtain ⟨o⟩ := hA
  exact o.zero h fun z => by rw [he, map_zero]

lemma high (hi : n < i) : Subsingleton (A.M i) := by
  refine ⟨fun x y => sub_eq_zero.mp (hA.eq_zero (sub_add_cancel n i) fun z => ?_)⟩
  have := A.low (i := n-i) (by omega)
  rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]

lemma injective (f : A ⟶ B) (hf : Injective (f.app n)) (i : ℤ) : Injective (f.app i) := by
  intro x y he
  refine sub_eq_zero.mp (hA.eq_zero (sub_add_cancel n i) fun z => hf ?_)
  rw [Hom.map_cup, map_sub, he, sub_self, map_zero, map_zero]

end PD

/-! ### Lefschetz class -/

def op (A : Coh) : CupOp ℂ A.M := ⟨A.cup⟩

lemma Hom.maps (f : A ⟶ B) : A.op.Maps B.op (fun i => f.app i) := by
  intro i j k h x y
  exact f.map_cup h x y

abbrev LClass (A : Coh) (d : ℕ) (h : A.M 2) : Prop := A.op.HardLefschetz d h

@[simp] lemma op_cup (A : Coh) (e : i+j=k) : A.op.cup e = A.cup e := rfl

section

variable {d : ℕ} {h : A.M 2} (L : A.LClass d h)
include L

lemma LClass.inj (e : 2+i=j) (hi : i < d) :
    Injective (A.cup e h) := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, i = (d:ℤ)-(n+1:ℕ) := ⟨((d:ℤ)-i-1).toNat, by omega⟩
  intro x y he
  apply (L.bijective (n+1) rfl hn).1
  rw [A.op.powMul_add _ _ _ _ (t := j) (by omega),
      A.op.powMul_add _ _ _ _ (t := j) (by omega) y,
      A.op.powMul_one, A.op.powMul_one, op_cup, he]

lemma LClass.surj (e : 2+i=j) (hj : (d:ℤ) < j) :
    Surjective (A.cup e h) := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, j = (d:ℤ)+(n+1:ℕ) := ⟨(j-(d:ℤ)-1).toNat, by omega⟩
  intro y
  obtain ⟨x,rfl⟩ := (L.bijective (n+1) (by omega) rfl).2 y
  rw [A.op.powMul_succ _ _ _ (t := i) (by omega)]
  exact ⟨_,rfl⟩

end

/-! ### Products -/

open scoped DirectSum TensorProduct

def cross (f : A ⟶ C) (g : B ⟶ C) (h : i+j=k) :
    A.M i ⊗[ℂ] B.M j →ₗ[ℂ] C.M k :=
  TensorProduct.lift ((C.cup h).compl₁₂ (f.app i) (g.app j))

@[simp] lemma cross_tmul (f : A ⟶ C) (g : B ⟶ C) (h : i+j=k) (x : A.M i) (y : B.M j) :
    cross f g h (x ⊗ₜ y) = C.cup h (f.app i x) (g.app j y) := rfl

abbrev XSum (A B : Coh) (k : ℤ) := ⨁ i : ℤ, A.M i ⊗[ℂ] B.M (k-i)

def crossSum (f : A ⟶ C) (g : B ⟶ C) (k : ℤ) :
    XSum A B k →ₗ[ℂ] C.M k :=
  DirectSum.toModule _ _ _ (fun _ => cross f g (by omega))

lemma crossSum_lof (f : A ⟶ C) (g : B ⟶ C) (k i : ℤ) (u : A.M i ⊗[ℂ] B.M (k-i)) :
    crossSum f g k (DirectSum.lof ℂ _ _ i u) = cross f g (by omega) u :=
  DirectSum.toModule_lof ..

/-- Product decomposition with Künneth lemma. -/
def Product (f : A ⟶ C) (g : B ⟶ C) : Prop := ∀ k, Bijective (crossSum f g k)

@[elab_as_elim] lemma xSum_induction {P : XSum A B k → Prop} (x : XSum A B k)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (tmul : ∀ (i : ℤ) (a : A.M i) (b : B.M (k-i)),
      P (DirectSum.lof ℂ _ _ i (a ⊗ₜ b))) : P x := by
  refine DirectSum.induction_on x zero (fun i u => ?_) add
  induction u using TensorProduct.inductionOn with
  | tmul a b => exact tmul i a b
  | add _ _ h g => rw [map_add]; exact add _ _ h g

namespace Product

variable {f : A ⟶ C} {g : B ⟶ C} (p : Product f g)
include p

@[elab_as_elim] lemma induction {P : C.M k → Prop} (x : C.M k)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (cup : ∀ (i : ℤ) (a : A.M i) (b : B.M (k-i)),
      P (C.cup (by omega) (f.app i a) (g.app _ b))) : P x := by
  obtain ⟨x,rfl⟩ := (p k).2 x
  induction x using xSum_induction with
  | zero => rwa [map_zero]
  | add _ _ h g => rw [map_add]; exact add _ _ h g
  | tmul => rw [crossSum_lof, cross_tmul]; exact cup ..

/-- Multiplication by a Lefschetz class from one factor remains injective
in degrees less than the dimension of that factor. -/
lemma inj {d : ℕ} {h : B.M 2} (L : B.LClass d h) {j k : ℤ}
    (e : 2+j=k) (hj : j < d) :
    Injective (C.cup e (g.app 2 h)) := by
  let m (i : ℤ) : A.M i ⊗[ℂ] B.M (j-i) →ₗ[ℂ] A.M i ⊗[ℂ] B.M (k-i) :=
    TensorProduct.map LinearMap.id (B.cup (by omega) h)
  have hi (i) : Injective (m i) := by
    by_cases hn : i < 0
    · have := A.low hn
      exact fun x y _ => Subsingleton.elim x y
    obtain ⟨r,hr⟩ := (B.cup (show 2+(j-i)=k-i by omega) h).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (L.inj _ (by omega)))
    have : TensorProduct.map LinearMap.id r ∘ₗ m i = LinearMap.id := by
      rw [show m i = TensorProduct.map _ _ from rfl, ← TensorProduct.map_comp,
        hr, LinearMap.id_comp, TensorProduct.map_id]
    exact Function.LeftInverse.injective (DFunLike.congr_fun this)
  have he (x : XSum A B j) :
      C.cup e (g.app 2 h) (crossSum f g j x) = crossSum f g k (DirectSum.lmap m x) := by
    induction x using xSum_induction with
    | zero => simp
    | add _ _ h g => rw [map_add, map_add, h, g, map_add, map_add]
    | tmul i a b =>
      rw [DirectSum.lmap_lof, crossSum_lof, cross_tmul, crossSum_lof]
      dsimp only [m]
      rw [TensorProduct.map_tmul, LinearMap.id_apply, cross_tmul, g.map_cup,
        rassoc rfl, comm_even (by decide : Even (2:ℤ))]
      exact C.assoc _ _ _ _ _ _
  intro x y heq
  obtain ⟨x,rfl⟩ := (p j).2 x
  obtain ⟨y,rfl⟩ := (p j).2 y
  rw [he, he] at heq
  have h := (DirectSum.lmap_eq_iff ..).mp ((p k).1 heq)
  exact congrArg _ (DFinsupp.ext fun i => hi i (h i))

end Product

/-! ### Alternating trace and points -/

def eTrace (f : A ⟶ A) : ℂ :=
  ∑ᶠ i, (i.negOnePow : ℤ) • LinearMap.trace ℂ (A.M i) (f.app i)

lemma eTrace_sum (f : A ⟶ A) :
    eTrace f = ∑ i ∈ A.degrees, (i.negOnePow : ℤ) • LinearMap.trace ℂ _ (f.app i) := by
  refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
  by_contra hn
  have := vanishes hn
  apply hi
  dsimp only
  rw [Subsingleton.elim (f.app i) 0, map_zero, smul_zero]

lemma eTrace_comm (f : A ⟶ B) (g : B ⟶ A) :
    eTrace (f ≫ g) = eTrace (g ≫ f) :=
  finsum_congr fun i => by rw [comp_app, comp_app, LinearMap.trace_comp_comm']

structure IsPoint (A : Coh) : Prop where
  rank : Module.finrank ℂ (A.M 0) = 1
  van {i : ℤ} : i ≠ 0 → Subsingleton (A.M i)

lemma IsPoint.eTrace_id (p : A.IsPoint) : eTrace (𝟙 A) = 1 := by
  unfold eTrace
  rw [finsum_eq_single _ 0]
  · simp [LinearMap.trace_id, p.rank]
  · intro i hi
    have := p.van hi
    rw [id_app, Subsingleton.elim LinearMap.id 0, map_zero, smul_zero]

/-- The cohomology of a finite disjoint union is the direct product. -/
def DisjointUnion {ι : Type} {X : ι → Coh} (f : ∀ i, A ⟶ X i) : Prop :=
  ∀ j, Bijective (LinearMap.pi (fun i => (f i).app j))

/-! ### MV package -/

/-- Weight operator acts by the expected scalar. -/
def WeightedAt (A : Coh) (i : ℤ) : Prop :=
  ∀ x, A.weight i x = i • x

def Weighted (A : Coh) : Prop := ∀ i, A.WeightedAt i

def Hom.Respects (f : A ⟶ B) : Prop :=
  ∀ i x, f.app i (A.weight i x) = B.weight i (f.app i x)

lemma WeightedAt.of_surjective (h : A.WeightedAt i) {f : A ⟶ B} (hf : f.Respects)
    (hs : Surjective (f.app i)) :
    B.WeightedAt i := by
  intro x
  obtain ⟨x,rfl⟩ := hs x
  rw [← hf, h, map_zsmul]

def fork (a : A ⟶ B) (b : A ⟶ C) (i : ℤ) : A.M i →ₗ[ℂ] B.M i × C.M i :=
  (a.app i).prod (b.app i)

def diff (c : B ⟶ D) (d : C ⟶ D) (i : ℤ) : B.M i × C.M i →ₗ[ℂ] D.M i :=
  (c.app i).coprod (-(d.app i))

lemma fork_apply (a : A ⟶ B) (b : A ⟶ C) (i : ℤ) (x : A.M i) :
    fork a b i x = (a.app i x, b.app i x) := rfl

lemma diff_apply (c : B ⟶ D) (d : C ⟶ D) (i : ℤ) (x : B.M i × C.M i) :
    diff c d i x = c.app i x.1 - d.app i x.2 := by rw [sub_eq_add_neg]; rfl

/-- Mayer–Vietoris square, with weights. -/
structure MV (a : A ⟶ B) (b : A ⟶ C) (c : B ⟶ D) (d : C ⟶ D) : Prop where
  atPair (i : ℤ) : Exact (fork a b i) (diff c d i)
  boundary (i j : ℤ) (h : j=i+1) :
    ∃ δ : D.M i →+ A.M j, Exact (diff c d i) δ ∧ Exact δ (fork a b j) ∧
      ∀ x, δ (D.weight i x) = A.weight j (δ x)
  ra : a.Respects
  rb : b.Respects
  rc : c.Respects
  rd : d.Respects

/-- Short-exact case. -/
structure ShortMV (a : A ⟶ B) (b : A ⟶ C) (c : B ⟶ D) (d : C ⟶ D) : Prop where
  exact (i : ℤ) : Exact (fork a b i) (diff c d i)
  injective (i : ℤ) : Injective (fork a b i)
  surjective (i : ℤ) : Surjective (diff c d i)

/-- Weights lie in degrees i and i−1. -/
def TwoWeights (A : Coh) : Prop :=
  ∀ i x, A.weight i (A.weight i x - i • x) = (i-1) • (A.weight i x - i • x)

lemma Weighted.two (h : A.Weighted) : A.TwoWeights := by
  intro i x
  rw [h i x, sub_self, map_zero, smul_zero]

namespace MV

variable {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D} (mv : MV a b c d)
include mv

lemma truncate (i j : ℤ) (h : j=i+1)
    (ha : A.WeightedAt j) (hd : D.TwoWeights) :
    Surjective (diff c d i) ∧ Injective (fork a b j) := by
  subst j
  obtain ⟨δ, h₁,h₂,hδ⟩ := mv.boundary i _ rfl
  have hz (x) : δ x = 0 := by
    have he := congrArg δ (hd i x)
    rw [map_zsmul, hδ, map_sub, map_zsmul, hδ, ha (δ x), ha, ← sub_smul,
      add_sub_cancel_left, one_smul, ← sub_eq_zero, ← sub_smul,
      show i+1-(i-1)=2 by omega, two_smul, ← two_smul ℂ] at he
    exact (smul_eq_zero_iff_right (by norm_num : (2:ℂ) ≠ 0)).mp he
  refine ⟨fun x => (h₁ x).mp (hz x), fun x y he => sub_eq_zero.mp ?_⟩
  obtain ⟨z,hz'⟩ := (h₂ (x-y)).mp (by rw [map_sub,he,sub_self])
  rw [← hz', hz]

lemma inj (ha : A.WeightedAt i) (hd : D.TwoWeights) : Injective (fork a b i) :=
  (mv.truncate (i-1) i (by omega) ha hd).2

lemma surj (ha : A.WeightedAt (i+1)) (hd : D.TwoWeights) : Surjective (diff c d i) :=
  (mv.truncate i (i+1) rfl ha hd).1

lemma short (ha : A.Weighted) (hd : D.Weighted) : ShortMV a b c d :=
  ⟨mv.atPair, fun _ => mv.inj (ha _) hd.two, fun _ => mv.surj (ha _) hd.two⟩

lemma kernel_weight (hd : D.WeightedAt (i-1)) (x : A.M i) (hx : fork a b i x = 0) :
    A.weight i x = (i-1) • x := by
  obtain ⟨δ, _,h₂,hδ⟩ := mv.boundary (i-1) i (by omega)
  obtain ⟨y,rfl⟩ := (h₂ x).mp hx
  rw [← hδ, hd y, map_zsmul]

lemma two (hb : B.Weighted) (hc : C.Weighted) (hd : D.Weighted) : A.TwoWeights := by
  intro i x
  apply mv.kernel_weight (hd _)
  rw [fork_apply, map_sub, map_sub, map_zsmul, map_zsmul,
    mv.ra, mv.rb, hb i, hc i, sub_self, sub_self]
  rfl

variable {U V W : Coh} {u : D ⟶ U} {v : D ⟶ V} {e : U ⟶ W} {f : V ⟶ W}

/-- Splice two MV squares in degree i:
the pure image from B,C injects on restriction to U,V. -/
lemma splice (mv' : MV u v e f) (hb : B.WeightedAt i) (hc : C.WeightedAt i)
    (hw : W.WeightedAt (i-1)) :
    Exact (fork a b i) (fork u v i ∘ₗ diff c d i) := by
  intro x
  rw [← mv.atPair i, LinearMap.comp_apply]
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  have he : i • diff c d i x = D.weight i (diff c d i x) := by
    rw [diff_apply, map_sub, ← mv.rc, ← mv.rd, hb, hc, smul_sub, map_zsmul, map_zsmul]
  rw [mv'.kernel_weight hw _ h, ← sub_eq_zero, ← sub_smul, sub_sub_cancel, one_smul] at he
  exact he

end MV

namespace ShortMV

variable {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D} (mv : ShortMV a b c d)
include mv

lemma comm (x : A.M i) : c.app i (a.app i x) = d.app i (b.app i x) := by
  have := (mv.exact i).apply_apply_eq_zero x
  rwa [diff_apply, fork_apply, sub_eq_zero] at this

lemma pull (x : C.M i) (hx : d.app i x = 0) :
    ∃ y, a.app i y = 0 ∧ b.app i y = x := by
  obtain ⟨y,hy⟩ := (mv.exact i (0,x)).mp (by simp [diff_apply, hx])
  exact ⟨y, congrArg Prod.fst hy, congrArg Prod.snd hy⟩

lemma onto (ha : Surjective (a.app i)) : Surjective (d.app i) := by
  intro x
  obtain ⟨⟨y,z⟩, rfl⟩ := mv.surjective i x
  obtain ⟨y,rfl⟩ := ha y
  refine ⟨b.app i y - z, ?_⟩
  rw [map_sub, ← mv.comm, diff_apply]

lemma inj {n : ℤ} (ha : A.PD n) (hb : Subsingleton (B.M n)) (i : ℤ) :
    Injective (b.app i) :=
  ha.injective b (fun _ _ h => mv.injective n (Prod.ext (Subsingleton.elim _ _) h)) i

end ShortMV

end Coh
end OAI.NumberTheory.Transcendence.Deep.Weil
