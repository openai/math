module

public import OAI.NumberTheory.RankCircuits.Aero.Case

/-! # Posting and contracting beam matrices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K X Y Z α : Type} [Field K] (P : Market S K)

def beam (p q : S) (A : α → X → Y → K) : Ledger P α :=
  post P (pair p q) (fun z x => A x z.1 z.2)


lemma beam_swap (p q : S) (A : α → X → Y → K) :
    beam P p q A = beam P q p (fun x j i => A x i j) :=
  post_eq (.prodComm ..) (fun _ _ _ h => ⟨h.2,h.1⟩) (fun _ => rfl)


/-- Beam contraction. -/
lemma fuse [Finite X] [Fintype Y] [Finite Z] (p q r : S)
    (A : α → X → Y → K) (B : α → Y → Z → K) :
    beam P p r (fun x i k => ∑ j, A x i j * B x j k) ≤
      beam P p q A + beam P q r B := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Z
  simp only [beam, post_add]
  refine post_forward _ (Layout.Pure.mul
    (Layout.pure_eq (M := pair p r) (f := fun a => (a.1.1.1,a.1.2.2))
      (fun _ _ _ h => ⟨h.1.1.1,h.1.2.2⟩) (Layout.local_snd _ _))
    (Layout.pure_eq (M := .atom q Y) (f := fun a => a.1.1.2) (g := fun a => a.1.2.1)
      (fun _ _ _ h => h.1.1.2) (fun _ _ _ h => h.1.2.1))) ?_ ?_ ?_

  · intro; split_ifs <;> simp
  · simp; grind
  · rintro ⟨i,k⟩
    ext x
    simp [Finset.sum_apply,Fintype.sum_prod_type,ite_and,ite_apply]

def diagonal (w : X → K) (i j : X) : K := if i = j then w i else 0

def Fare [Finite X] (p q : S) (w : X → K) (c : ℝ) : Prop :=
  P.q.val (pair p q) (fun a => diagonal w a.1 a.2) ≤ c

lemma fare_one [Finite X] [Nonempty X] (p q : S) :
    Fare P p q (fun _ : X => 1) (P.q.dist p q * mass X) :=
  (P.q.val_wire p q X).le

lemma fare_soft [Fintype X] (p q : S) {w : X → K} {c : ℝ}
    (h : soft (P.q.dist p q) (fun i => scaleBot P.k (logBot (P.v (w i)))) ≤ c) :
    Fare P p q w c := by
  have g : (fun a : X × X => diagonal w a.1 a.2) = View.push (fun i => (i,i)) w := by
    funext ⟨i,j⟩
    simp [diagonal,View.push_apply,ite_and]
  rw [Fare,g,P.q.val_label (s:={p,q}) (by simp) _ _ (by simp [pair,or_imp,eq_comm])]
  exact h


variable {P}

lemma Fare.send [Finite X] [Finite Y] {p q : S} {w : Y → K} {c : ℝ}
    (h : Fare P p q w c) (r : S) (A : α → X → Y → K) :
    beam P r q (fun x i j => A x i j * w j) ≤ beam P r p A + coin c := by
  let := Fintype.ofFinite Y
  refine le_trans ?_ (add_le_add le_rfl (post_le_coin _ h))
  simpa [diagonal] using! fuse P r p q A (fun _ => diagonal w)


lemma Fare.double [Finite X] [Finite Y] {p q p' q' : S}
    {w : X → K} {v : Y → K} {c d : ℝ} (h : Fare P p p' w c) (g : Fare P q q' v d)
    (A : α → X → Y → K) :
    beam P p' q' (fun x i j => A x i j * w i * v j) ≤ beam P p q A + coin (c+d) := by
  rw [map_add,←add_assoc]
  refine (g.send _ (fun x i j => A x i j * w i)).trans (add_le_add ?_ le_rfl)
  rw [beam_swap,beam_swap P p q]
  exact h.send _ _

def kiosk (P : Market S K) (p : S) (f : α → X → K) : Ledger P α :=
  post P (.atom p X) (fun i x => f x i)

lemma beam_kiosk (p : S) (A : α → X → Y → K) :
    beam P p p A = kiosk P p (fun x (a : X × Y) => A x a.1 a.2) :=
  post_eq (.refl _) (fun _ _ _ h e => Prod.ext (h.1 e) (h.2 e)) (fun _ => rfl)

lemma kiosk_sum {I : Type} [Fintype I] {X : I → Type} (p : S) (A : ∀ i, α → X i → K) :
    (∑ i, kiosk P p (A i)) = kiosk P p (fun x (y : ∀ i, X i) => ∏ i, A i x (y i)) := by
  rw [show (∑ i, kiosk P p (A i)) = _ from post_sum ..]
  refine post_eq (.refl _) (fun _ _ _ h e => funext (fun i => h i e)) ?_
  intro; ext; simp [Finset.prod_apply]


variable [Finite α] [Nonempty α] [Finite X] [Nonempty X]

lemma kiosk_via {C : ℝ} (hk : 0 ≤ P.k) (p : S) (f : α → X → K) (u : α → Y)
    (hu : ∀ x y, u x = u y → f x = f y) (hb : ∀ x i, P.v (f x i) ≤ Real.exp C) :
    kiosk P p f ≤ stamp P p u + coin (P.k*C + P.q.dist p p *
      (mass (Set.range u) + mass X)) := by
  let Y' := Set.range u
  let := Fintype.ofFinite Y'
  let uu := Set.rangeFactorization u
  let g (y : Y') := f y.property.choose
  have he (x) : g (uu x) = f x := hu _ _ (uu x).property.choose_spec
  let A x (_ : Unit) (y : Y') : K := if uu x = y then 1 else 0
  have h := fuse P p p p A (fun _ => g)
  simp [A,he] at h

  refine le_trans ?_ (h.trans (add_le_add ?_ ?_))
  · exact le_of_eq (post_eq (Equiv.punitProd _).symm (fun _ _ _ h => ⟨fun _ => rfl,h⟩) (fun _ => rfl))
  · apply le_of_eq
    exact post_eq (Equiv.punitProd _) (fun _ _ _ h => h.2) (by intro; ext; congr! 3)
  rw [beam_kiosk]
  refine post_le_coin (fun y : Y' × X => g y.1 y.2) ?_
  rw [WithBot.coe_add,QPrice.dist_eq,Finset.pair_eq_singleton,← mass_prod]
  apply P.q.val_le_of_entry_le (by simp) (by simpa using Layout.supp_atom p _)
  intro y
  rw [logBot]
  split
  · exact bot_le
  · apply WithBot.coe_le_coe.mpr
    refine mul_le_mul_of_nonneg_left ((Real.log_le_log ?_ (hb _ _)).trans_eq (Real.log_exp C)) hk
    exact lt_of_le_of_ne (P.v.nonneg _) (Ne.symm ‹_›)


lemma beam_via {C : ℝ} [Finite Y] [Nonempty Y] (hk : 0 ≤ P.k)
    (p : S) (A : α → X → Y → K) (u : α → Z)
    (hu : ∀ x y, u x = u y → A x = A y) (hb : ∀ x i j, P.v (A x i j) ≤ Real.exp C) :
    beam P p p A ≤ stamp P p u + coin (P.k*C + P.q.dist p p *
      (mass (Set.range u) + (mass X + mass Y))) := by
  rw [beam_kiosk, ← mass_prod]
  exact kiosk_via hk _ _ _ (by intros; rw [hu _ _ ‹_›]) (fun _ _ => hb ..)
