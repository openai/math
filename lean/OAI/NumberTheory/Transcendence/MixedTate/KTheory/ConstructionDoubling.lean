module

public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Tensor
public import OAI.NumberTheory.Transcendence.Geo.Cx.Telescope
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Weights and doubling

Elementary weight arguments in rational homology.
A simplicial set with a product has a doubling map `x ↦ product x x`.
Under suitable hypotheses this acts with eigenvalues `2^n`, i.e.,
diagonally with nonnegative integral weights. We will be particularly
interested in weight 1.

* `InWeights`: bookkeeping via sums of eigenvectors.
* `Doubling`: hypotheses on an object in graded rational vector spaces.
  It should be a quotient of the homology of a simplicial set with
  product. Doubling should be multiplicative on homology; product
  should descend to the quotient; and multiplication by any point on
  either side should act trivially on the quotient. `Doubling.positive`
  gives positive weights in strictly positive homological degrees.
  This follows inductively as the deviation of doubling from times-two
  comes from products in lower positive degrees by Künneth. The mixed
  terms are all weight ≥ two.
* `Selects`: quotient selecting weight one.
* `Selector`: chain-level telescope selecting weight one by repeatedly
  cutting out all the other weights, for a single endomorphism acting on
  homology with nonnegative integral weights.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
open Function

section

variable {V W T : Type*}
  [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]
  [AddCommGroup T] [Module ℚ T]
  {d : V →+ V} {e : W →+ W} {f : T →+ T}
  {S S' : Set ℕ} {x x' : V} {y : W} {m n : ℕ}

/-- Span of eigenvectors with the indicated weights. -/
def weightSpace (d : V →+ V) (S : Set ℕ) : Submodule ℚ V :=
  ⨆ n : S, Module.End.eigenspace d.toRatLinearMap (2^n.val)

def InWeights (d : V →+ V) (S : Set ℕ) (x : V) : Prop := x ∈ weightSpace d S

namespace InWeights

lemma zero : InWeights d S 0 := Submodule.zero_mem _

lemma add (hx : InWeights d S x) (hx' : InWeights d S x') : InWeights d S (x+x') :=
  Submodule.add_mem _ hx hx'

lemma sub (hx : InWeights d S x) (hx' : InWeights d S x') : InWeights d S (x-x') :=
  Submodule.sub_mem _ hx hx'

lemma neg (hx : InWeights d S x) : InWeights d S (-x) := Submodule.neg_mem _ hx

lemma smul (hx : InWeights d S x) (c : ℚ) : InWeights d S (c • x) :=
  Submodule.smul_mem _ c hx

lemma eigen (hn : n ∈ S) (hx : d x = (2:ℚ)^n • x) : InWeights d S x :=
  Submodule.mem_iSup_of_mem (⟨n, hn⟩ : S) (Module.End.mem_eigenspace_iff.mpr hx)

@[elab_as_elim]
lemma induction {P : V → Prop} (hx : InWeights d S x)
    (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (eigen : ∀ n ∈ S, ∀ x, d x = (2:ℚ)^n • x → P x) : P x :=
  Submodule.iSup_induction (motive := P) _ hx
    (fun n x hx => eigen n n.2 x (Module.End.mem_eigenspace_iff.mp hx)) zero add

lemma mono (hx : InWeights d S x) (h : S ⊆ S') : InWeights d S' x := by
  exact hx.induction zero (fun _ _ => add) (fun _ hn _ => eigen (h hn))

lemma map (hx : InWeights d S x) (g : V →+ W) (h : ∀ x, e (g x) = g (d x)) :
    InWeights e S (g x) := by
  refine hx.induction ?_ ?_ ?_
  · rw [map_zero]; exact zero
  · intro x y hx hy
    rw [map_add]; exact hx.add hy
  · intro n hn x hx
    exact eigen hn (by rw [h, hx, map_rat_smul])

lemma pair {U : Set ℕ} (hx : InWeights d S x) (hy : InWeights e S' y)
    (p : V →+ W →+ T) (h : ∀ x y, f (p x y) = p (d x) (e y))
    (hU : ∀ m ∈ S, ∀ n ∈ S', m+n ∈ U) : InWeights f U (p x y) := by
  refine hx.induction ?_ ?_ (fun m hm x hx => ?_)
  · rw [map_zero, AddMonoidHom.zero_apply]; exact zero
  · intro _ _ hx hy
    rw [map_add, AddMonoidHom.add_apply]; exact hx.add hy
  refine hy.induction ?_ ?_ ?_
  · rw [map_zero]; exact zero
  · intro _ _ ha hb
    rw [map_add]; exact ha.add hb
  · intro n hn y hy
    exact eigen (hU _ hm _ hn)
      (by rw [h, hx, hy, map_rat_smul p, AddMonoidHom.smul_apply, map_rat_smul, pow_add, mul_smul])

lemma empty (hx : InWeights d ∅ x) : x = 0 :=
  hx.induction rfl (fun _ _ ha hb => by rw [ha, hb, zero_add])
    (fun _ hn => (Set.notMem_empty _ hn).elim)

lemma finite (hx : InWeights d S x) :
    ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ S ∧ InWeights d ↑F x := by
  refine hx.induction ⟨∅, by simp, zero⟩ ?_ ?_
  · rintro _ _ ⟨F,hF,hx⟩ ⟨G,hG,hy⟩
    refine ⟨F ∪ G, ?_⟩
    rw [Finset.coe_union]
    exact ⟨Set.union_subset hF hG, (hx.mono Set.subset_union_left).add (hy.mono Set.subset_union_right)⟩
  · exact fun n hn _ hx => ⟨{n}, by simpa, eigen (by simp) hx⟩

lemma erase (hx : InWeights d S x) (n : ℕ) :
    InWeights d (S \ {n}) (d x - (2:ℚ)^n • x) := by
  refine hx.induction ?_ ?_ ?_
  · rw [map_zero, smul_zero, sub_self]
    exact zero
  · intro _ _ ha hb
    rw [map_add, smul_add, add_sub_add_comm]
    exact ha.add hb
  · intro m hm x hx
    rw [hx, ← sub_smul]
    obtain rfl|hne := eq_or_ne m n
    · rw [sub_self, zero_smul]
      exact zero
    · exact (eigen (S := S \ {n}) ⟨hm, hne⟩ hx).smul _

lemma divide (hx : InWeights d S x) (hn : n ∉ S) :
    ∃ y, InWeights d S y ∧ d y - (2:ℚ)^n • y = x := by
  refine hx.induction ⟨0, zero, by simp⟩ ?_ ?_
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b, ha.add hb, by rw [map_add, smul_add, add_sub_add_comm]⟩
  · intro m hm x hx
    refine ⟨_, (eigen hm hx).smul (2^m-2^n)⁻¹, ?_⟩
    have hne : (2:ℚ)^m ≠ 2^n :=
      (pow_right_strictMono₀ (by decide : (1:ℚ)<2)).injective.ne (by rintro rfl; contradiction)
    rw [map_rat_smul, smul_comm ((2:ℚ)^n), ← smul_sub, hx, ← sub_smul,
      inv_smul_smul₀ (sub_ne_zero.mpr hne)]

lemma erase_finset {F : Finset ℕ} (hx : InWeights d ↑(insert n F : Finset ℕ) x) :
    InWeights d ↑F (d x - (2:ℚ)^n • x) :=
  (hx.erase n).mono (by
    rintro m ⟨hm,h⟩
    exact (Finset.mem_insert.mp hm).resolve_left h)

lemma of_erase (hn : n ∈ S) (hx : InWeights d (S \ {n}) (d x - (2:ℚ)^n • x)) :
    InWeights d S x := by
  obtain ⟨y,hy,h⟩ := hx.divide (n := n) (by simp)
  have : InWeights d S (x-y) := by
    refine eigen hn ?_
    rw [map_sub, smul_sub, sub_eq_sub_iff_sub_eq_sub, h]
  exact sub_add_cancel x y ▸ this.add (hy.mono Set.sdiff_subset)

lemma of_injective (g : V →+ W) (h : ∀ x, e (g x) = g (d x))
    (hg : Injective g) (hx : InWeights e S (g x)) : InWeights d S x := by
  replace hx := hx.finite
  obtain ⟨F,hF,hx⟩ := hx
  refine mono ?_ hF
  clear hF
  induction F using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.coe_empty] at hx
    rw [hg (hx.empty.trans (map_zero g).symm)]
    exact zero
  | @insert n F hn ih =>
    apply of_erase (n := n) (by simp)
    have h' := hx.erase_finset
    rw [h, ← map_rat_smul, ← map_sub] at h'
    refine (ih h').mono ?_
    exact fun m hm => ⟨Finset.mem_insert_of_mem hm, fun he => hn ((show m=n from he) ▸ hm)⟩

open Cx

lemma cl {X : Cx} [X.Scalar ℚ] {f : X ⟶ₖ X} {i : ℤ} {x : X.E i}
    (hx : InWeights (f.f i) S x) (h : X.Cycle x) : InWeights (f.H i) S (X.cl x) := by
  let Z : Submodule ℚ (X.E i) := (X.dLinear ℚ rfl).ker
  let g : Z →+ Z := AddMonoidHom.mk' (fun z => ⟨_,Cx.Cycle.map (show X.Cycle z.1 from z.2) f⟩)
    (fun _ _ => Subtype.ext (map_add (f.f i) _ _))
  let q : Z →+ X.H i := X.cyclesCl i
  rw [cl_def h]
  exact map (x := (⟨x,h⟩ : Z)) (d := g)
    (of_injective Z.subtype.toAddMonoidHom (fun _ => rfl) Subtype.val_injective hx)
    q (fun z => by
      have hq (z : Z) : q z = X.cl z.1 := X.cyclesCl_apply _
      rw [hq, hq]
      exact f.H_cl z.2)

end InWeights
end
end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

namespace OAI.NumberTheory.Transcendence.SC
open Cx
universe u

/-- Rational homology. -/
abbrev rh (X : SSet) (i : ℤ) := (chains X).H i

variable {X Y Z : SSet.{u}} {i j k : ℤ}

abbrev rhMap (f : X ⟶ Y) {i : ℤ} : rh X i →+ rh Y i :=
  (chainsMap f).H i

lemma rhMap_id (x : rh X i) : rhMap (𝟙 X) x = x := by simp [rhMap]
lemma rhMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : rh X i) :
    rhMap (f ≫ g) x = rhMap g (rhMap f x) := by simp [rhMap, chainMap_comp]

def rhPoint (x : X _⦋0⦌) : rh X 0 := (chains X).cl (single X (by decide) x 1)

lemma rhMap_point (f : X ⟶ Y) (x : X _⦋0⦌) :
    rhMap f (rhPoint x) = rhPoint (f.app _ x) := by
  simp [rhPoint, rhMap, cycle_chain_zero]

@[elab_as_elim] lemma rhPoint_induction {P : rh X 0 → Prop} (z : rh X 0)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (point : ∀ x (r : ℚ), P (r • rhPoint x)) : P z := by
  obtain ⟨c,-,rfl⟩ := Cx.cl_surj z
  induction c using chain_induction_at (n:=0) (i:=0) (by decide) with
  | zero => rwa [Cx.cl_zero]
  | add _ _ h h' =>
    rw [Cx.cl_add (cycle_chain_zero _) (cycle_chain_zero _)]
    exact add _ _ h h'
  | single x r =>
    rw [show r = r • (1:ℚ) by simp, single_smul, Cx.cl_smul _ (cycle_chain_zero _)]
    exact point x r

lemma rh_pos (hi : 0 < i) : Subsingleton (rh X i) := by
  have := chain_isLE ℚ X i hi
  infer_instance

lemma rhMap_const (hi : i ≠ 0) (y : Y _⦋0⦌) (x : rh X i) :
    rhMap (SSet.const y) x = 0 := by
  have := Cx.single.subsingleton (A := ℚ) hi
  unfold rhMap
  rw [(constHomotopy ℚ X y).H_eq, Hom.comp_H, AddMonoidHom.comp_apply,
    Subsingleton.elim ((aug _ _).H _ _) 0, map_zero]

abbrev rhCross (h : i+j=k) : rh X i →+ rh Y j →+ rh (X ⊗ Y) k :=
  (cross ℚ X Y).H h

lemma rhMap_cross {X' Y'} (f : X ⟶ X') (g : Y ⟶ Y') (h : i+j=k) (x : rh X i) (y : rh Y j) :
    rhMap (f ⊗ₘ g) (rhCross h x y) = rhCross h (rhMap f x) (rhMap g y) :=
  (cross_maps ℚ f g).H h x y

lemma rhCross_point_left (x : X _⦋0⦌) (y : rh Y j) :
    rhCross (zero_add j) (rhPoint x) y = rhMap (lift (SSet.const x) (𝟙 Y)) y := by
  obtain ⟨y,hy,rfl⟩ := Cx.cl_surj y
  unfold rhCross rhMap rhPoint
  rw [Pairing.H_cl _ _ (cycle_chain_zero _) hy, Hom.H_cl _ hy]
  exact congrArg _ ((couple X Y).pair_vertex_left _ 1 _ (fun _ _ => rfl) _ one_mul y)

lemma rhCross_point_right (x : rh X i) (y : Y _⦋0⦌) :
    rhCross (add_zero i) x (rhPoint y) = rhMap (lift (𝟙 X) (SSet.const y)) x := by
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
  unfold rhCross rhMap rhPoint
  rw [Pairing.H_cl _ _ hx (cycle_chain_zero _), Hom.H_cl _ hx]
  exact congrArg _ ((couple X Y).pair_vertex_right _ 1 _ (fun _ _ => rfl) _ mul_one x)

lemma rhMap_fst_cross (pt : Y _⦋0⦌) (hj : j ≠ 0)
    (h : i+j=k) (x : rh X i) (y : rh Y j) :
    rhMap (fst X Y) (rhCross h x y) = 0 := by
  rw [show fst X Y = (𝟙 X ⊗ₘ SSet.const pt) ≫ fst X Y from rfl,
    rhMap_comp, rhMap_cross, rhMap_const hj, map_zero, map_zero]

lemma rhMap_snd_cross (pt : X _⦋0⦌) (hi : i ≠ 0)
    (h : i+j=k) (x : rh X i) (y : rh Y j) :
    rhMap (snd X Y) (rhCross h x y) = 0 := by
  rw [show snd X Y = (SSet.const pt ⊗ₘ 𝟙 Y) ≫ snd X Y from rfl,
    rhMap_comp, rhMap_cross, rhMap_const hi, map_zero, AddMonoidHom.zero_apply, map_zero]

@[elab_as_elim]
lemma rhMixed_induction {P : rh (X ⊗ Y) k → Prop} (z : rh (X ⊗ Y) k)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (left : ∀ x : X _⦋0⦌, ∀ y, P (rhMap (lift (SSet.const x) (𝟙 Y)) y))
    (right : ∀ x, ∀ y : Y _⦋0⦌, P (rhMap (lift (𝟙 X) (SSet.const y)) x))
    (both : ∀ i j (h : i+j=k), i < 0 → j < 0 → ∀ x y, P (rhCross h x y)) : P z := by
  refine (cross_kunneth ℚ X Y).induction_on z zero ?_ add
  intro i j h x y
  change P (rhCross h x y)
  obtain hi|rfl|hi := gt_trichotomy i 0
  · rwa [(rh_pos hi).allEq x 0, map_zero, AddMonoidHom.zero_apply]
  · obtain rfl : j=k := by omega
    induction x using rhPoint_induction with
    | zero => rwa [map_zero, AddMonoidHom.zero_apply]
    | add _ _ h h' => rw [map_add, AddMonoidHom.add_apply]; exact add _ _ h h'
    | point =>
      rw [map_rat_smul, AddMonoidHom.smul_apply, ← map_rat_smul, rhCross_point_left]
      exact left ..
  obtain hj|rfl|hj := gt_trichotomy j 0
  · rwa [(rh_pos hj).allEq y 0, map_zero]
  · obtain rfl : i=k := by omega
    induction y using rhPoint_induction with
    | zero => rwa [map_zero]
    | add _ _ h h' => rw [map_add]; exact add _ _ h h'
    | point =>
      rw [map_rat_smul, ← AddMonoidHom.smul_apply, ← map_rat_smul, rhCross_point_right]
      exact right ..
  exact both i j h hi hj x y

end OAI.NumberTheory.Transcendence.SC

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
open SC

section
variable {X : SSet} {V : ℤ → AddCommGrpCat}
  {i j k : ℤ}

def dbl (μ : X ⊗ X ⟶ X) : X ⟶ X :=
  lift (𝟙 X) (𝟙 X) ≫ μ

abbrev rhProd (μ : X ⊗ X ⟶ X) (h : i+j=k) : rh X i →+ rh X j →+ rh X k :=
  (rhCross h).compr₂ (rhMap μ)

lemma rhProd_apply (μ : X ⊗ X ⟶ X) (h : i+j=k) (x : rh X i) (y : rh X j) :
    rhProd μ h x y = rhMap μ (rhCross h x y) := rfl

/-- Hypotheses: multiplicative doubling and quotient by translations.
No finiteness or connectedness assumed. -/
structure Doubling (μ : X ⊗ X ⟶ X) (q : ∀ i, rh X i →+ V i) (d : ∀ i, V i →+ V i) : Prop where
  inhabited : Nonempty (X _⦋0⦌)
  surj : ∀ i, Function.Surjective (q i)
  dbl_q {i : ℤ} (x) : d i (q i x) = q i (rhMap (dbl μ) x)
  comm {i : ℤ} (z : rh (X ⊗ X) i) :
    rhMap (μ ≫ dbl μ) z = rhMap ((dbl μ ⊗ₘ dbl μ) ≫ μ) z
  left {i : ℤ} (x : X _⦋0⦌) y : q i (rhProd μ (zero_add i) (rhPoint x) y) = q i y
  right {i : ℤ} x (y : X _⦋0⦌) : q i (rhProd μ (add_zero i) x (rhPoint y)) = q i x
  mul {i j k : ℤ} (h : i+j=k) : ∃ g : V i →+ V j →+ V k,
    ∀ x y, q k (rhProd μ h x y) = g (q i x) (q j y)

namespace Doubling
variable {μ : X ⊗ X ⟶ X} {q : ∀ i, rh X i →+ V i} {d : ∀ i, V i →+ V i}
  (H : Doubling μ q d)
include H

lemma point_eq (x y : X _⦋0⦌) : q 0 (rhPoint x) = q 0 (rhPoint y) :=
  (H.right _ y).symm.trans (H.left x _)

variable [∀ i, Module ℚ (V i)]

lemma zero (x : V 0) : d 0 x = x := by
  obtain ⟨x,rfl⟩ := H.surj _ x
  induction x using rhPoint_induction with
  | zero => simp
  | add _ _ h h' => rw [map_add, map_add, h, h']
  | point => rw [map_rat_smul, map_rat_smul, H.dbl_q, rhMap_point, H.point_eq _ _]

private lemma prod_high (h : i+j=k) {x : rh X i} {y : rh X j}
    (hx : InWeights (d i) (Set.Ici 1) (q i x)) (hy : InWeights (d j) (Set.Ici 1) (q j y)) :
    InWeights (d k) (Set.Ici 2) (q k (rhProd μ h x y)) := by
  obtain ⟨g,hg⟩ := H.mul h
  rw [hg]
  refine hx.pair hy g ?_ (fun m hm n hn => add_le_add (show 1≤m from hm) (show 1≤n from hn))
  intro a b
  obtain ⟨a,rfl⟩ := H.surj _ a
  obtain ⟨b,rfl⟩ := H.surj _ b
  rw [H.dbl_q, H.dbl_q]
  rw [← hg, ← hg, H.dbl_q, rhProd_apply, rhProd_apply, ← rhMap_comp,
    H.comm, rhMap_comp, rhMap_cross]

private lemma mixed_aux (hk : k < 0)
    (ih : ∀ i : ℤ, k < i → i < 0 → ∀ x, InWeights (d i) (Set.Ici 1) x)
    (z : rh (X ⊗ X) k) :
    InWeights (d k) (Set.Ici 2)
      (q k (rhMap μ z) - (q k (rhMap (fst X X) z) + q k (rhMap (snd X X) z))) := by
  obtain ⟨pt⟩ := H.inhabited
  induction z using rhMixed_induction with
  | zero => simp; exact InWeights.zero
  | add _ _ h h' =>
    simp only [map_add]
    rw [add_add_add_comm (q k (rhMap (fst X X) _)), add_sub_add_comm]
    exact h.add h'
  | left =>
    rw [← rhMap_comp _ (fst X X), lift_fst, rhMap_const hk.ne, map_zero,
      ← rhMap_comp _ (snd X X), lift_snd, rhMap_id,
      ← rhCross_point_left, ← rhProd_apply, H.left, zero_add, sub_self]
    exact InWeights.zero
  | right =>
    rw [← rhMap_comp _ (fst X X), lift_fst, rhMap_id,
      ← rhMap_comp _ (snd X X), lift_snd, rhMap_const hk.ne, map_zero,
      ← rhCross_point_right, ← rhProd_apply, H.right, add_zero, sub_self]
    exact InWeights.zero
  | both i j h hi hj x y =>
    rw [rhMap_fst_cross pt hj.ne, rhMap_snd_cross pt hi.ne, map_zero, add_zero, sub_zero]
    exact H.prod_high h (ih i (by omega) hi _) (ih j (by omega) hj _)

theorem positive (hk : k < 0) (x : V k) : InWeights (d k) (Set.Ici 1) x := by
  induction h : (-k).toNat using Nat.strong_induction_on generalizing k with
  | h n ih =>
    obtain ⟨x,rfl⟩ := H.surj _ x
    have w := H.mixed_aux hk (fun _ _ hi x => ih _ (by omega) hi x rfl)
      (rhMap (lift (𝟙 X) (𝟙 X)) x)
    rw [← rhMap_comp, ← rhMap_comp, ← rhMap_comp, lift_fst, lift_snd,
      rhMap_id, ← dbl, ← H.dbl_q] at w
    apply InWeights.of_erase (Set.self_mem_Ici (a := 1))
    rw [pow_one, two_smul]
    exact w.mono (fun n hn => by have : 2 ≤ n := hn; exact ⟨show 1 ≤ n by omega, show n ≠ 1 by omega⟩)

lemma mixed (hk : k < 0) (z : rh (X ⊗ X) k) :
    InWeights (d k) (Set.Ici 2)
      (q k (rhMap μ z) - (q k (rhMap (fst X X) z) + q k (rhMap (snd X X) z))) :=
  H.mixed_aux hk (fun _ _ hi => H.positive hi) z

lemma all (x : V k) : InWeights (d k) Set.univ x := by
  obtain hk|rfl|hk := lt_trichotomy k 0
  · exact (H.positive hk x).mono (Set.subset_univ _)
  · exact InWeights.eigen (Set.mem_univ 0) (by rw [pow_zero, one_smul, H.zero])
  · obtain ⟨x,rfl⟩ := H.surj _ x
    rw [(rh_pos hk).allEq x 0, map_zero]
    exact InWeights.zero

end Doubling

end

/-! ## Selecting weight 1 -/

open Function

def cut {V : Type*} [AddCommGroup V] [Module ℚ V] (n : ℕ) (x y : V) : V :=
  (2 - (2 : ℚ)^n)⁻¹ • (x - (2:ℚ)^n • y)

def schedule (r : ℕ) : ℕ := if (Nat.unpair r).1 = 1 then 0 else (Nat.unpair r).1

lemma schedule_ne (r) : schedule r ≠ 1 := by
  rw [schedule]; split <;> simp_all

lemma schedule_cofinal {n : ℕ} (hn : n ≠ 1) (r : ℕ) :
    ∃ s ≥ r, schedule s = n :=
  ⟨Nat.pair n r, Nat.right_le_pair .., by rw [schedule, Nat.unpair_pair, ite_eq_right hn]⟩

section
variable {V W T : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup T]
  [Module ℚ V] {d : V →+ V} {x : V}

lemma map_cut [Module ℚ W] {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W]
    (f : F) (n : ℕ) (x y : V) :
    f (cut n x y) = cut n (f x) (f y) := by
  simp [cut, map_rat_smul]

lemma cut_two {n : ℕ} (hn : n ≠ 1) (x : V) :
    cut n ((2:ℚ) • x) x = x := by
  have h : 2 - (2:ℚ)^n ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    simpa using (pow_right_strictMono₀ (by decide : (1:ℚ)<2)).injective.ne hn.symm
  rw [cut, ← sub_smul, inv_smul_smul₀ h]

lemma cut_sub {n : ℕ} (hn : n ≠ 1) (x y : V) :
    cut n x y - y = (2 - (2 : ℚ)^n)⁻¹ • (x - (2:ℚ) • y) := by
  calc
    _ = cut n x y - cut n ((2:ℚ) • y) y := by rw [cut_two hn]
    _ = _ := by rw [cut, cut, ← smul_sub, sub_sub_sub_cancel_right]

/-- A finite number of cut operations annihilates any combination
of weights other than one. Stated in a form allowing extra data. -/
lemma InWeights.eliminate (hx : InWeights d {n | n ≠ 1} x) (P : V → Prop) (h : P x)
    (hs : ∀ x, P x → ∀ n, n ≠ 1 → P (cut n (d x) x)) : P 0 := by
  replace hx := hx.finite
  obtain ⟨F,hF,hx⟩ := hx
  induction F using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.coe_empty] at hx
    exact hx.empty ▸ h
  | @insert n F _ ih =>
    exact ih (hs x h n (hF (Finset.mem_insert_self _ _)))
      (fun _ hm => hF (Finset.mem_insert_of_mem hm)) (hx.erase_finset.smul _)

lemma InWeights.diff_two (hx : InWeights d Set.univ x) :
    InWeights d {n | n ≠ 1} (d x - (2:ℚ) • x) := by
  simpa using (hx.erase 1).mono (show (Set.univ \ {1}) ⊆ {n | n ≠ 1} from fun _ h => h.2)

structure Selects (d : V →+ V) (π : V →+ W) : Prop where
  weights (x : V) : InWeights d Set.univ x
  surj : Surjective π
  kernel (x : V) : π x = 0 ↔ InWeights d {n | n ≠ 1} x

lemma Selects.post {π : V →+ W} (h : Selects d π) (f : W →+ T) (hf : Bijective f) :
    Selects d (f.comp π) where
  weights := h.weights
  surj := hf.2.comp h.surj
  kernel x := by rw [AddMonoidHom.comp_apply, ← map_zero f, hf.1.eq_iff, h.kernel]

lemma Selects.pre [Module ℚ W] {e : W →+ W} {π : V →+ T} (h : Selects d π) (f : W →+ V)
    (hf : Bijective f) (he : ∀ x, d (f x) = f (e x)) : Selects e (π.comp f) where
  weights _ := .of_injective f he hf.1 (h.weights _)
  surj := h.surj.comp hf.2
  kernel _ := (h.kernel _).trans ⟨InWeights.of_injective f he hf.1, fun w => w.map f he⟩

lemma Selects.map_cut {π : V →+ W} (h : Selects d π) {n : ℕ} (hn : n ≠ 1) (x : V) :
    π (cut n (d x) x) = π x := by
  rw [← sub_eq_zero, ← map_sub, h.kernel, cut_sub hn]
  exact (h.weights x).diff_two.smul _

lemma Selects.map_d [Module ℚ W] {π : V →+ W} (h : Selects d π) (x : V) :
    π (d x) = (2:ℚ) • π x := by
  rw [← map_rat_smul, ← sub_eq_zero, ← map_sub, h.kernel]
  exact (h.weights x).diff_two

end

namespace Selector
open Cx

variable {X : Cx} [X.Scalar ℚ] (d : X ⟶ₖ X) {i : ℤ}

def trans (r : ℕ) : X ⟶ₖ X :=
  cut (schedule r) d (Hom.id _)

lemma trans_H (r : ℕ) (x : X.H i) :
    (trans d r).H i x = cut (schedule r) (d.H i x) x := by simp [trans, cut]

abbrev output := tel (X := fun _ => X) (trans d)

abbrev ι (r : ℕ) : X ⟶ₖ output d := tel.ι (trans d) r

lemma succ (r : ℕ) (x : X.H i) :
    (ι d (r+1)).H i (cut (schedule r) (d.H i x) x) = (ι d r).H i x := by
  rw [← trans_H]
  exact tel.ι_succ_H ..

attribute [local instance] factLinearRat

lemma killed (r : ℕ) {x : X.H i} (hx : InWeights (d.H i) {n | n ≠ 1} x) :
    (ι d r).H i x = 0 := by
  refine hx.induction (map_zero _) (fun _ _ h h' => by rw [map_add, h, h', add_zero]) ?_
  intro n hn y hy
  obtain ⟨s,hrs,hs⟩ := schedule_cofinal hn r
  induction hrs using Nat.decreasingInduction with
  | self =>
    rw [← succ, hs, cut, hy, sub_self, smul_zero, map_zero]
  | of_succ _ _ ih =>
    rw [← succ, cut, hy, ← sub_smul, map_rat_smul, map_rat_smul, ih, smul_zero, smul_zero]

lemma equal (r : ℕ) {x : X.H i} (hx : InWeights (d.H i) Set.univ x) :
    (ι d r).H i x = (ι d 0).H i x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    symm
    rw [← ih, ← succ, ← sub_eq_zero, ← map_sub, cut_sub (schedule_ne _)]
    exact killed _ _ (hx.diff_two.smul _)

theorem selects (hd : ∀ x, InWeights (d.H i) Set.univ x) :
    Selects (d.H i) ((ι d 0).H i) where
  weights := hd
  surj x := by
    obtain ⟨r,x,rfl⟩ := tel.H_surj _ x
    exact ⟨x,(equal d r (hd x)).symm⟩
  kernel x := by
    refine ⟨fun hx => ?_, killed d 0⟩
    let S := weightSpace (d.H i) {n | n ≠ 1}
    let q := S.mkQ.toAddMonoidHom
    have mem (y : X.H i) : q y = 0 ↔ InWeights (d.H i) {n | n ≠ 1} y :=
      Submodule.Quotient.mk_eq_zero S
    have hq (r : ℕ) (y : X.H i) : q ((trans d r).H i y) = q y := by
      rw [trans_H, ← sub_eq_zero, ← map_sub, mem, cut_sub (schedule_ne _)]
      exact (hd y).diff_two.smul _
    have h := tel.HDesc_ι (X := fun _ => X) (t := trans d) (fun _ => q) hq (n := 0) x
    rw [hx, map_zero] at h
    exact (mem x).mp h.symm

end Selector
end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
