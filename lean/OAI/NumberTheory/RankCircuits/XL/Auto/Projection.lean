module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Discard

/-!
# Splitting tail localization on locally finite modules
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology
variable (p : Primes) (t : Primes → ℤ_[p])
variable {X Y : Type*}
  [AddCommGroup X] [DistribMulAction GA X] [Module ℤ_[p] X] [SMulCommClass GA ℤ_[p] X]
  [AddCommGroup Y] [DistribMulAction GA Y] [Module ℤ_[p] Y] [SMulCommClass GA ℤ_[p] Y]


private lemma collision {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ i n : ℕ, 0 < n ∧ i ≤ n ∧ f i = f (i+n) := by
  obtain ⟨a,b,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun a : ℕ => f (2^a))
  obtain ⟨a,b,h,e⟩ : ∃ a b : ℕ, a < b ∧ f (2^a) = f (2^b) := by
    rcases lt_or_gt_of_ne h with h|h
    · exact ⟨_,_,h,e⟩
    · exact ⟨_,_,h,e.symm⟩
  have l : 2^a * 2 ≤ (2 : ℕ)^b := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) h
  have : 0 < (2 : ℕ)^a := by positivity
  exact ⟨2^a,2^b-2^a, by omega, by omega, by rw [Nat.add_sub_cancel' (by omega),e]⟩

variable {p}

private lemma cut_exists {U : Submodule ℤ_[p] X} (finite : (U : Set X).Finite)
    {q : Primes} (h : ∀ x ∈ U, Hec q x ∈ U) {x : X} (m : x ∈ U) :
    ∃ n : ℕ, 0 < n ∧ cutOp p t q n x ∈ U ∧
      nilAt p t q (cutOp p t q n x) ∧ cutOp p t q n (x - cutOp p t q n x) = 0 := by
  let D : Module.End ℤ_[p] X := deviation p t q
  have dx (i : ℕ) : (D ^ i) x ∈ U := by
    induction i with
    | zero => simpa
    | succ _ j =>
      rw [pow_succ',Module.End.mul_apply]
      exact U.sub_mem (h _ j) (U.smul_mem _ j)
  have : Finite U := finite
  obtain ⟨i,n,pos,l,e⟩ := collision (fun i => (⟨_,dx i⟩ : U))
  have e : (D ^ i) x = (D ^ (i+n)) x := congrArg Subtype.val e
  have k : (D ^ n) (cutOp p t q n x) = 0 := by
    have a : (D ^ i) (cutOp p t q n x) = 0 := by
      rw [cutOp_apply,map_sub, ← Module.End.mul_apply, ← pow_add, sub_eq_zero]
      exact e
    have b : D ^ n = D ^ (n-i) * D ^ i := by rw [← pow_add,Nat.sub_add_cancel l]
    rw [b,Module.End.mul_apply,a,map_zero]
  refine ⟨n,pos,U.sub_mem m (dx n),⟨n,k⟩,?_⟩
  rw [map_sub,sub_eq_zero]
  exact (show cutOp p t q n (cutOp p t q n x) = _ by rw [cutOp_apply,k,sub_zero]).symm

lemma exists_local_mem {U : Submodule ℤ_[p] X} (finite : (U : Set X).Finite)
    (h : ∀ᶠ q in cofinite, ∀ x ∈ U, Hec q x ∈ U) {x : X} (m : x ∈ U) :
    ∃ y ∈ U, Localized p t y ∧ Discard p t (x-y) := by
  let S := {y | y ∈ U ∧ Discard p t (x-y)}
  let f (y : X) := {q | nilAt p t q y}
  have fin : S.Finite := finite.subset (fun _ e => e.1)
  obtain ⟨y,⟨my,dy⟩,max⟩ := fin.exists_maximalFor f S ⟨x,m,by rw [sub_self]; exact .zero⟩
  refine ⟨y,my,?_,dy⟩
  by_contra hy
  have : Finite U := finite
  have often : ∃ᶠ q in cofinite, ¬ nilAt p t q y := not_eventually.mp hy
  have w : ∃ᶠ q in cofinite, ∃ z : U, q ∉ f y ∧ q ∈ f z ∧ f y ⊆ f z ∧
      ∃ n : ℕ, 0 < n ∧ cutOp p t q n (y-z) = 0 := by
    refine (often.and_eventually h).mono ?_
    rintro q ⟨a,b⟩
    obtain ⟨n,pos,M,c,k⟩ := cut_exists t finite b my
    exact ⟨⟨_,M⟩,a,c,(fun _ h => nilAt.cut h q n),n,pos,k⟩
  obtain ⟨z,w⟩ := frequently_exists.mp w
  have dz : Discard p t (y-z) := by
    intro T s
    obtain ⟨q,⟨_,_,_,n,pos,e⟩,mq⟩ := (w.and_eventually (eventually_mem_set.mpr s)).exists
    apply Burns.next _ q mq n pos
    rw [e]
    exact .zero
  have Mz : (z : X) ∈ S := ⟨z.property,by simpa using dy.add dz⟩
  obtain ⟨q,a,b,c,_⟩ := w.exists
  exact a (max Mz c b)

variable (p X) in
/-- Locally finite for cofinite Hecke algebra. -/
class TailFinite : Prop where
  window (x : X) : ∃ U : Submodule ℤ_[p] X, x ∈ U ∧ (U : Set X).Finite ∧
    ∀ᶠ q in cofinite, ∀ x ∈ U, Hec q x ∈ U

variable [TailFinite p X]

lemma exists_local (x : X) : ∃ y, Localized p t y ∧ Discard p t (x-y) := by
  obtain ⟨_,m,f,h⟩ := TailFinite.window (p := p) x
  obtain ⟨y,_,e⟩ := exists_local_mem t f h m
  exact ⟨y,e⟩

def chooseLocal (x : X) : X := (exists_local t x).choose

lemma chooseLocal_spec (x : X) :
    Localized p t (chooseLocal t x) ∧ Discard p t (x - chooseLocal t x) :=
  (exists_local t x).choose_spec

lemma chooseLocal_eq (x y : X) (h : Localized p t y) (d : Discard p t (x-y)) :
    chooseLocal t x = y :=
  (chooseLocal_spec t x).1.unique_of_discard (chooseLocal_spec t x).2 h d

variable (p) in
/-- Tail projection. -/
def proj : Module.End ℤ_[p] X where
  toFun := chooseLocal t
  map_add' x y :=
    chooseLocal_eq t _ _
      ((chooseLocal_spec t x).1.add (chooseLocal_spec t y).1)
      (by rw [add_sub_add_comm]; exact (chooseLocal_spec t x).2.add (chooseLocal_spec t y).2)
  map_smul' a x :=
    chooseLocal_eq t _ (a • _) ((chooseLocal_spec t x).1.smul a)
      (by rw [← smul_sub]; exact (chooseLocal_spec t x).2.smul a)

lemma proj_local (x : X) : Localized p t (proj p t x) := (chooseLocal_spec t x).1
lemma proj_discard (x : X) : Discard p t (x - proj p t x) := (chooseLocal_spec t x).2

lemma proj_shift [AdSmooth X] (g : GA) (x : X) :
    proj p t (g • x) = g • proj p t x :=
  chooseLocal_eq t _ _ ((proj_local t x).shift g)
    (by rw [← smul_sub]; exact (proj_discard t x).shift g)

lemma proj_mem {W : Submodule ℤ_[p] X}
    (h : ∀ᶠ q in cofinite, ∀ x ∈ W, Hec q x ∈ W) {x : X} (m : x ∈ W) :
    proj p t x ∈ W := by
  obtain ⟨V,v,f,k⟩ := TailFinite.window (p := p) x
  have e : ∀ᶠ q in cofinite, ∀ x ∈ V ⊓ W, Hec q x ∈ (V ⊓ W : Submodule ℤ_[p] X) :=
    (k.and h).mono (fun _ r _ y => ⟨r.1 _ y.1,r.2 _ y.2⟩)
  obtain ⟨y,my,l,d⟩ := exists_local_mem t (U := V ⊓ W) (f.subset (fun _ i => i.1)) e (show x ∈ _ from ⟨v,m⟩)
  have : proj p t x = y := chooseLocal_eq t _ _ l d
  exact this.symm ▸ my.2

variable {t}

lemma Localized.proj_eq {x : X} (h : Localized p t x) : proj p t x = x :=
  chooseLocal_eq t _ _ h (by rw [sub_self]; exact .zero)

lemma Discard.proj_zero {x : X} (h : Discard p t x) : proj p t x = 0 :=
  chooseLocal_eq t _ _ .zero (by simpa)

variable {F : Type*} [FunLike F X Y] [LinearMapClass F ℤ_[p] X Y]

lemma map_proj_of_local (f : F) (m : ∀ (g : GA) x, f (g • x) = g • f x)
    (x : X) (h : Localized p t (f x)) :
    f (proj p t x) = f x :=
  ((proj_local t x).map f m).unique_of_discard (x := f x)
    (by rw [← map_sub]; exact (proj_discard t x).map f m) h
    (by rw [sub_self]; exact .zero)

variable (t)

lemma map_proj [TailFinite p Y] (f : F) (m : ∀ (g : GA) x, f (g • x) = g • f x)
    (x : X) :
    f (proj p t x) = proj p t (f x) :=
  (chooseLocal_eq t _ _ ((proj_local t x).map f m)
    (by rw [← map_sub]; exact (proj_discard t x).map f m)).symm

end OAI.NumberTheory.RankCircuits.XL.Auto
