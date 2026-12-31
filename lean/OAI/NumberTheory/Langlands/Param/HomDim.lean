module

public import OAI.NumberTheory.Langlands.Representative
import OAI.NumberTheory.Langlands.FRep.FRepHom
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Hom dimensions of parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G : Type*} [Group G] [TopologicalSpace G]
  (P Q R : Param G)

@[simp] theorem homDim_zero_left : (0 : Param G).homDim P = 0 :=
  (rep_zero.homDim (.refl _)).trans P.rep.homDim_zero_left

@[simp] theorem homDim_zero_right : P.homDim 0 = 0 :=
  ((FRep.Iso.refl _).homDim rep_zero).trans P.rep.homDim_zero_right

@[simp] theorem homDim_add_left :
    (P + Q).homDim R = P.homDim R + Q.homDim R :=
  ((P.rep_add Q).homDim (.refl _)).trans (FRep.homDim_prod_left ..)

@[simp] theorem homDim_add_right :
    P.homDim (Q + R) = P.homDim Q + P.homDim R :=
  ((FRep.Iso.refl _).homDim (Q.rep_add R)).trans (FRep.homDim_prod_right ..)

variable {P Q} in
theorem Simple.homDim [DecidableEq (Param G)] (hp : P.Simple) (hq : Q.Simple) :
    P.homDim Q = if P = Q then 1 else 0 := by
  split
  · subst Q
    exact FRep.Simple.homDim_self hp
  · exact FRep.Simple.homDim_zero hp hq (by simpa)

theorem homDim_comm : P.homDim Q = Q.homDim P := by
  classical
  induction P using simple_induction with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | simple X hx =>
    induction Q using simple_induction with
    | zero => simp
    | add _ _ h₁ h₂ => simp [h₁, h₂]
    | simple Y hy => rw [hx.homDim hy, hy.homDim hx]; simp only [eq_comm]

/-- The additive map for `homDim`. -/
def homDimHomLeft : Param G →+ ℕ where
  toFun x := x.homDim Q
  map_zero' := homDim_zero_left ..
  map_add' _ _ := homDim_add_left ..

@[simp] theorem homDimHomLeft_apply (x : Param G) : (homDimHomLeft Q) x = x.homDim Q := rfl

@[simp] theorem homDim_sum_left {ι : Type*} (s : Finset ι) (p : ι → Param G) :
    (∑ i ∈ s, p i).homDim Q = ∑ i ∈ s, (p i).homDim Q :=
  map_sum (homDimHomLeft Q) p s

@[simp] theorem homDim_multiset_sum_left (s : Multiset (Param G)) :
    s.sum.homDim Q = (s.map (·.homDim Q)).sum :=
  map_multiset_sum (homDimHomLeft Q) s

@[simp] theorem homDim_nsmul_left (n : ℕ) (x : Param G) :
    (n • x).homDim Q = n * x.homDim Q :=
  map_nsmul (homDimHomLeft Q) n x

/-- The additive map for `homDim`. -/
def homDimHomRight : Param G →+ ℕ where
  toFun x := P.homDim x
  map_zero' := homDim_zero_right ..
  map_add' _ _ := homDim_add_right ..

@[simp] theorem homDimHomRight_apply (x : Param G) : (homDimHomRight P) x = P.homDim x := rfl

@[simp] theorem homDim_sum_right {ι : Type*} (s : Finset ι) (p : ι → Param G) :
    P.homDim (∑ i ∈ s, p i) = ∑ i ∈ s, P.homDim (p i) :=
  map_sum (homDimHomRight P) p s

@[simp] theorem homDim_multiset_sum_right (s : Multiset (Param G)) :
    P.homDim s.sum = (s.map (P.homDim ·)).sum :=
  map_multiset_sum (homDimHomRight P) s

@[simp] theorem homDim_nsmul_right (n : ℕ) (x : Param G) :
    P.homDim (n • x) = n * P.homDim x :=
  map_nsmul (homDimHomRight P) n x

theorem homDim_mono {P' Q' : Param G} (hp : P ≤ P') (hq : Q ≤ Q') :
    P.homDim Q ≤ P'.homDim Q' := by
  obtain ⟨A, rfl⟩ := hp
  obtain ⟨B, rfl⟩ := hq
  rw [homDim_add_left, homDim_add_right]
  exact le_self_add.trans le_self_add

theorem homDim_self_pos_iff : 0 < P.homDim P ↔ P ≠ 0 := by
  classical
  constructor
  · rintro h rfl
    simp at h
  · intro h
    obtain ⟨A, ha, hs⟩ := exists_simple_le h
    exact lt_of_lt_of_le (by simp [hs.homDim hs]) (A.homDim_mono A ha ha)

@[simp] theorem homDim_dual [ContinuousInv G] :
    P.dual.homDim Q.dual = P.homDim Q :=
  (P.rep_dual.homDim Q.rep_dual).trans
    ((P.rep.homDim_dual Q.rep).trans (Q.homDim_comm P))

variable {P}

theorem Simple.count_eq_homDim [DecidableEq (Param G)] (hp : P.Simple)
    (s : Multiset (Param G)) (h : ∀ A ∈ s, A.Simple) :
    s.count P = P.homDim s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨ha, h⟩ := Multiset.forall_mem_cons.mp h
    rw [Multiset.count_cons, ih h, Multiset.sum_cons, homDim_add_right, hp.homDim ha,
      add_comm]

end OAI.NumberTheory.Langlands.Param
