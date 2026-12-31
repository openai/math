module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Slack
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Listeners

/-!
# Hearing families from toll bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}
variable [Db.Law]

/-- Finite toll prescription. -/
structure Basket (J : Type) where
  s : Finset J
  c : J → ℝ
  nonneg : ∀ j ∈ s, 0 ≤ c j

variable {J : Type}

namespace Basket

def fee (a : Basket J) (x : ℝ) (v : J → ℝ) :=
  x - ∑ j ∈ a.s, a.c j * v j

variable (a : Basket J)

section

omit [Db.Law]

lemma fee_congr {x x'} {v v'} (h : x = x') (k : ∀ j ∈ a.s, v j = v' j) :
    a.fee x v = a.fee x' v' :=
  congrArg₂ (· - ·) h (Finset.sum_congr rfl (fun j m => congrArg (a.c j * ·) (k j m)))

lemma fee_le {x} {v} (h : ∀ j, 0 ≤ v j) :
    a.fee x v ≤ x :=
  sub_le_self _ (Finset.sum_nonneg fun j m => mul_nonneg (a.nonneg j m) (h j))

lemma fee_add (x y) (v w) :
    a.fee (x+y) (fun j => v j + w j) = a.fee x v + a.fee y w := by
  simp only [fee,mul_add,Finset.sum_add_distrib]; ring

lemma fee_sub (x y) (v w) :
    a.fee (x-y) (fun j => v j - w j) = a.fee x v - a.fee y w := by
  simp only [fee,mul_sub,Finset.sum_sub_distrib]; ring

end

variable (e : J → Test A B)

def toll (i : I) (X : (A i).C) :=
  a.fee (len _ X) (fun j => len _ (e j i X))

def tollD (i : I) (X : (Db (A i).C).Obj) :=
  a.fee ((price _).r base X) (fun j => (price _).r base ((op (e j i)).ob X))

def Valid (U : UFrame I) : Prop :=
  ∀ᶠ i in U.f, ∀ X, 0 ≤ a.toll e i X

variable {e}

omit [Db.Law] in
lemma exact (p : ∀ j, Paid U (e j)) :
    ∀ᶠ i in U.f, ∀ j ∈ a.s, (e j i).Exact :=
  (eventually_all_finset _).mpr fun j _ => (p j).exact

lemma dim (p : ∀ j, Paid U (e j)) (h : a.Valid e U) :
    ∀ᶠ i in U.f, Dimmer (D := (Db (A i).C).triCat) (a.tollD e i) := by
  filter_upwards [a.exact p,h] with i k l
  constructor
  · intro X x
    exact (a.fee_le (fun _ => (price _).r_nonneg _ _)).trans
      (((price _).r_le_mass _ _).trans_eq ((price _).mass_of_isZero x))
  · intro X Y Z t
    obtain ⟨D,E,z,m⟩ := slack (B i).C t
    rw [← sub_nonneg]
    refine (add_nonneg (l D) (l E)).trans_eq ?_
    unfold toll tollD
    rw [← fee_add, ← fee_add, ← fee_sub]
    exact a.fee_congr z.symm (fun j b => (m _ (k j b) (mark (k j b))).symm)

lemma toll_skiff (p : ∀ j, Paid U (e j)) (X : Entries A) :
    ∀ᶠ i in U.f, a.tollD e i (skiff U X i) = a.toll e i (X i) := by
  filter_upwards [a.exact p] with i k
  exact a.fee_congr (up_r _) (fun j b => (rep_len ((mark (k j b)).rep (itself _))).symm)

lemma restitute {X : (yard U A).Obj}
    (h : ∀ j, (harbor U B).Gone (runTest (e j) X))
    {ε : ℝ} (k : 0 < ε) :
    ∀ᶠ i in U.f, (price _).r base (X i) ≤ a.tollD e i (X i) + ε := by
  have m (j) : Tendsto (fun i => (price _).r base (runTest (e j) X i)) U.f (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => (price _).r_nonneg ..)
      (.of_forall fun _ => (price _).r_le_mass ..) (h j).2
  have z : Tendsto (fun i => ∑ j ∈ a.s, a.c j * (price _).r base (runTest (e j) X i))
      U.f (𝓝 0) := by
    simpa using tendsto_finsetSum a.s (fun j _ => (m j).const_mul (a.c j))
  filter_upwards [z.eventually (ge_mem_nhds k)] with i g
  exact (sub_add_cancel _ _).ge.trans (add_le_add_right g _)

end Basket
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
