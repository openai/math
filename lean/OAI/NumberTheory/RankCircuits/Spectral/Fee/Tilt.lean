/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Shrink
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Part
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Loss

open NSA Dynamo Tally

variable {G : Scale} {A : Arena G} {V : A.Obj}

/-- With a nonnegative concession a, charge for failure of
`i X ≤ X + a`. -/
def toll (i : V.Aut) (a : G.R) : Loss V :=
  owe i (-a)

@[legal] lemma legal_toll : Legal (@toll _ A) := by unfold toll; legal

lemma toll_apply {a : G.R} (ha : 0 ≤ a) (i : V.Aut) (X) :
    toll i a X = (i X).owe X (-a) := by
  rw [toll,owe_apply,min_eq_left (by cash)]

lemma mute_toll {S : Set V.Aut} {i} (hi : i ∈ S) (a) :
    Mute S (toll i a) := mute_owe hi _

lemma toll_mul {a b : G.R} (ha : 0 ≤ a) (hb : 0 ≤ b) (i j : V.Aut) (X) :
    toll (i*j) (a+b) X ≤ toll i a X + toll j b X := by
  rw [toll_apply (add_nonneg ha hb),toll_apply ha,toll_apply hb,
    ← i.owe (j X) X (-b), add_comm ((i X).owe _ _), add_comm a b, neg_add]
  exact Pt.owe_triangle ..

lemma toll_sort {a : G.R} (ha : 0 ≤ a) (i : V.Aut) (X) :
    let U := (i X).shift (-a)
    toll i a (X ⊓ U) + toll i a (X ⊔ U) ≤ toll (i*i) (a+a) X := by
  intro U
  rw [toll_apply ha,toll_apply ha,toll_apply (add_nonneg ha ha),
    i.map_inf,i.map_sup, inf_comm X U, sup_comm X U]
  refine (Pt.owe_sort ..).trans ?_
  unfold U
  rw [Pt.owe_shift_right,sub_self,Pt.owe_self,max_self,zero_mul,zero_add,
    i.map_shift,Pt.owe_shift,neg_add]
  exact le_rfl

variable [A.BoxCompact]

/-- If the dyadic costs are charged at weight at least four times the box
radius, individual debts cannot decrease as the exponent doubles. -/
lemma debt_double {S : Set V.Aut} {a c b : G.R} {i : V.Aut}
    {Z : Pin → V.Pt} (w) {L : Loss V}
    (box : ∀ p, (Z p).box b) (nn : 0 ≤ b)
    (hi : ∀ j ∈ S, Commute j i) (ha : 0 ≤ a)
    (pos : 0 < c) (big : 4*b ≤ c)
    (part : Part S (c • toll i a) L) :
    toll i a (L.prox w Z) ≤ toll (i*i) (a+a) (L.prox w Z) := by
  let X := L.prox w Z
  let U := (i X).shift (-a)
  have s := L.slope_l1 w box nn (X ⊔ U)
  have r := L.slope_l1 w box nn (i.symm ((X ⊓ U).shift a))
  have d : X.d₁ (X ⊔ U) = toll i a X := by
    unfold U; rw [toll_apply ha]
    flat X (i X); cash
  have d' : (i X).d₁ ((X ⊓ U).shift a) = toll i a X := by
    unfold U; rw [toll_apply ha]
    flat X (i X); cash
  rw [d] at s
  rw [← i.d₁, i.apply_symm,d',
    ← part.big.silent hi (i.symm _),i.apply_symm,L.shift] at r
  have lu : part.rest U = part.rest X :=
    (part.rest.shift _ _).trans (part.mute_rest.silent hi X)
  have k := part.rest.sort X U
  rw [lu] at k
  have cost : c * (2*toll i a X - toll i a (X ⊓ U) - toll i a (X ⊔ U)) ≤
      4*b*toll i a X := by
    cash [part.rest_apply X, part.rest_apply (X ⊓ U), part.rest_apply (X ⊔ U),
      smul_apply (toll i a) c X, smul_apply (toll i a) c (X ⊓ U),
      smul_apply (toll i a) c (X ⊔ U)]
  cash only [pos, big, cost, toll_sort ha i X]

/-- Enforcement across a legal dyadic family. -/
lemma enforce {S : Set V.Aut} {b c : G.R}
    (i : ℕˢ → V.Aut) (li : Legal i) (a : ℕˢ → G.R) (la : Legal a)
    {Z : Pin → V.Pt} (w) {L : Loss V}
    (box : ∀ p, (Z p).box b) (nn : 0 ≤ b)
    (pos : 0 < c) (big : 4*b ≤ c) {n : ℕˢ} (hn : G.Mod n) (far : 2*b ≤ a n)
    (ha : ∀ m < n, 0 ≤ a m)
    (dbl : ∀ m < n, i (m+1) = i m * i m ∧ a (m+1) = a m + a m)
    (central : ∀ m < n, ∀ j ∈ S, Commute j (i m))
    (part : ∀ m < n, Part S (c • toll (i m) (a m)) L)
    {k : ℕˢ} (le : k ≤ n) :
    toll (i k) (a k) (L.prox w Z) = 0 := by
  let X := L.prox w Z
  let f (m) := toll (i m) (a m) X
  have g := (L.stable w).box Z box
  have zero : f n = 0 := by
    unfold f
    rw [toll_apply (by cash), Pt.owe_eq_zero, ← Pt.tail_eq_zero]
    exact (((i n).box X _).mpr g).tail_zero g (by cash)
  refine le_antisymm (le_trans ?_ zero.le) ((toll _ _).nonneg _)
  change f k ≤ f n
  let r := n - k
  have d : r + k = n := by unfold r; standardize with le; omega
  have md : G.Mod r := by
    have : (r : ℝˢ) ≤ n := by unfold r; standardize; exact_mod_cast Nat.sub_le n k
    trop
  suffices f (0 + k) ≤ f (r + k) by rwa [d, show 0 + k = k by standardize; simp] at this
  apply Legal.ascend (f := fun m => f (m+k)) (by unfold f; legal) md
  intro j hj
  rw [show j+1+k = (j+k)+1 by standardize; omega]
  let m := j+k
  have hm : m < n := by unfold m; standardize with hj d; omega
  change f m ≤ f (m+1)
  unfold f
  rw [(dbl m hm).1, (dbl m hm).2]
  exact debt_double w box nn (central m hm) (ha m hm) pos big (part m hm)

end OAI.NumberTheory.RankCircuits.Arena.Loss
