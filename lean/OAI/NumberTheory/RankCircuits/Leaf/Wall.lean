/- Changed for OAI.NumberTheory.EllipticRank: spare signals. -/
module

public import OAI.NumberTheory.RankCircuits.Leaf.Scroll
public import OAI.NumberTheory.RankCircuits.Leaf.Sample

/-! Boundary losses in rounded motion. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Leaf
open NSA Growth ScaleSeq Igneous
open scoped Rack
open Ramp MatTrop
namespace Ice
set_option synthInstance.maxSize 4096
variable {E : EC.Env} {n : ℕˢ} {F G H : Shape}

section

variable {m : ℕ} [NeZero m] {A B : Type} {r : ℝ}


private theorem wall (p : 0 ≤ r) :
    (unif (ZMod m)).event (fun x => ¬ |torLift x| ≤ m/2-r) ≤ (2*r+1)/m := by
  rw [event_unif_card,Nat.card_eq_fintype_card (α:=ZMod m),ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let X := {x : ZMod m // ¬ |torLift x| ≤ m/2-r}
  change (Nat.card X : ℝ) ≤ _
  have near (x : X) : |(x.val.val : ℝ)-m/2| < r := by
    have h := x.prop
    have u := congrArg (Nat.cast (R:=ℝ)) (x.val.valMinAbs_natAbs_eq_min)
    rw [Nat.cast_natAbs,Nat.cast_min,Nat.cast_sub x.val.val_lt.le] at u
    unfold torLift at h
    cash
  rcases isEmpty_or_nonempty X with h|h
  · rw [Nat.card_of_isEmpty,Nat.cast_zero]; cash
  obtain ⟨y,hy⟩ := Finite.exists_min (fun x : X => x.val.val)
  have t (x : X) : x.val.val-y.val.val < ⌈2*r⌉₊ := by
    rw [Nat.lt_ceil,Nat.cast_sub (hy x)]
    cash [near x,near y]
  let f : X → Fin ⌈2*r⌉₊ := fun x => ⟨_,t x⟩
  have l := Nat.card_le_card_of_injective f (by
    intro a b e
    have : a.val.val-y.val.val=b.val.val-y.val.val := congrArg Fin.val e
    exact Subtype.ext (ZMod.val_injective m (by have := hy a; have := hy b; omega)))
  rw [Nat.card_fin] at l
  exact (Nat.cast_le.mpr l).trans (Nat.ceil_lt_add_one (by cash)).le


open scoped Classical

private theorem union2 (p : Prob A) (P Q : A → Prop) :
    p.event (fun x => ¬(P x ∧ Q x)) ≤ p.event (fun x => ¬ P x) + p.event (fun x => ¬ Q x) := by
  unfold Prob.event
  rw [← Prob.avg_add]
  apply p.avg_mono
  intro x
  by_cases P x <;> by_cases Q x <;> simp [*]

private theorem walls [Finite A] [Nonempty A] [Finite B] (p : 0 ≤ r)
    {X : A → B → ZMod m} (h : Uniform X) :
    (unif A).event (fun a => ¬∀ i, |torLift (X a i)| ≤ m/2-r) ≤
      Nat.card B * ((2*r+1)/m) := by
  let := Fintype.ofFinite B
  have l (i : B) :
      (unif A).event (fun a => ¬ |torLift (X a i)| ≤ m/2-r) ≤ (2*r+1)/m := by
    have u : Uniform (fun a => X a i) :=
      h.comp ((Uniform.equiv (Equiv.piSplitAt i _)).comp Uniform.fst)
    exact (congrArg (fun s => s.event (fun x => ¬|torLift x| ≤ m/2-r)) u).trans_le (wall p)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => l i)
  unfold Prob.event
  rw [← Prob.avg_sum]
  apply Prob.avg_mono; intro a
  split
  · rename_i n
    obtain ⟨i,hi⟩ := not_forall.mp n
    exact le_trans (by rw [ite_eq_left hi]) (Finset.single_le_sum (by intros; positivity) (Finset.mem_univ i))
  · positivity
end

def jigsaw (A B C D E : Type) :
    (A × B × C × D × A × E) ≃ ((A × A) × B × C × D × E) where
  toFun := fun (x,b,c,d,y,e) => ((x,y),b,c,d,e)
  invFun := fun ((x,y),b,c,d,e) => (x,b,c,d,y,e)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

@[internal] def lift (H : Shape) : HPerm (Packet E) :=
  ★[e := scroll (E:=E) H]((jigsaw ..).trans
    ((e.prodCongr (Equiv.refl _)).trans (jigsaw ..).symm))

@[internal] def screen : Packet E ⟶ᵢ Plane E := ★(fun p => (p.1,p.2.2.2.2.1))

theorem screen_lift (H : Shape) (p : Packet E) :
    screen (lift H p) = scroll H (screen p) := by
  standardize; rfl

@[internal] def event {A : Obj.{0}} [f : HFinite A] [n : Nonempty A] (P : IPred A) : ℝˢ :=
  ★(letI := f; letI := n; (unif A).event P)

@[internal] def boundary (H : Shape) : IPred (Packet E) :=
  opack fun p => truthData (¬ Good H (screen p))

theorem safe (H : Shape) {p : Packet E} (b : p ∉ boundary H) :
    Good H (screen p) := by standardize with b; exact not_not.mp b

private theorem belts {m : ℕ} [NeZero m] {A B : Type}
    [Finite A] [Nonempty A] [Finite B] {r : ℝ} (p : 0 ≤ r)
    {X : A → (B → ZMod m) × (B → ZMod m)} (u : Uniform X)
    (e f : Equiv.Perm ((B → ZMod m) × (B → ZMod m))) :
    let ok (b : B → ZMod m) := ∀ i, |torLift (b i)| ≤ m/2-r
    (unif A).event (fun a => ¬(ok (X a).1 ∧ ok (e (X a)).1 ∧ ok (f (X a)).2)) ≤
      3 * (Nat.card B * ((2*r+1)/m)) := by
  rw [show (3:ℝ) = 1+(1+1) by norm_num,add_mul,add_mul,one_mul]
  exact (union2 ..).trans (add_le_add (walls p (u.comp Uniform.fst))
    ((union2 ..).trans (add_le_add
      (walls p ((u.comp (Uniform.equiv e)).comp Uniform.fst))
      (walls p ((u.comp (Uniform.equiv f)).comp Uniform.snd)))))


theorem wall_loss (E : EC.Env) (H : Shape) :
    glacierS.Tiny (event (boundary (E:=E) H)) := by
  have p : 0 ≤ expU 2000 := by trop
  have b : 0 ≤ event (boundary (E:=E) H) := by
    standardize; exact Prob.event_nonneg ..
  have c : event (boundary (E:=E) H) ≤
      3 * (hcard Marker * ((2*expU 2000+1)/ master E)) := by
    unfold boundary Good centerMark
    generalize scroll (E:=E) H = f
    generalize turn (E:=E) H = e
    standardize with p
    exact belts p ((Uniform.equiv (jigsaw ..)).comp Uniform.fst) e f
  trop [dim]

end Ice
end OAI.NumberTheory.RankCircuits.Leaf
