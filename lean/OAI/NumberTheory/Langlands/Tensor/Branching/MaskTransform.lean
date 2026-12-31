module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Broadcast
import OAI.NumberTheory.Langlands.Tensor.Contract
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product

/-!
# Decoding two-page wire masks

A source is described sparsely by its rows. The letter (origin) controls
a permutation identifying the far ends of wires; grouping into cables
is implicit. To extract a broadcast (a desired pair of vectors at the
two ends for every cable), we need leg maps whose product gives the
rank-one matrix, up to scalar. Such maps are constructed by a difference
of matrices attached to masks differing by a bit.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

open Finset Classical

variable {X K : Type} [Field K] {p : Price X K}

private theorem reweight {α J : Type} [Finite α] (hp : p.Law .trivial)
    (A : Format X α) (t : α → K) (w : J → α → K)
    (h : ∀ j, ∃ x, ∀ a b, A.eqAt x a b → w j a = w j b)
    (s : Finset J) :
    p.eval A (fun a => (∏ j ∈ s, w j a) * t a) ≤ p.eval A t := by
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    simp_rw [prod_insert hj, mul_assoc]
    obtain ⟨x,hx⟩ := h j
    refine (hp.of_restricts (.weight A x (w j) hx _ (fun a => ?_))).trans ih
    by_cases e : w j a = 0
    · simp [e]
    · exact (Tariff.charge_trivial e).le

variable {S L δ : Type} [Fintype S] [Fintype L] [Fintype δ]
  (hp : p.Law .trivial) (o : X) (x : S → X)

include hp

private theorem price_base [Nonempty L] [Nonempty δ] :
    p.eval (star o x L δ) (fun _ => 1) = 0 := by
  let t (_ : L) := (1:K)
  let u (_ : S) (_ : δ) := (1:K)
  rw [show (fun _ => (1:K)) = (fun i => t i.1 * tpi u i.2) from by ext; simp [tpi,u,t],
    star, hp.prod, hp.pi, hp.single]
  have e {B : Type} [Fintype B] [Nonempty B] :
      Tariff.trivial.vec (fun _ : B => (1:K)) = 0 := Tariff.vec_trivial
        (fun h => one_ne_zero (congrFun h (Classical.arbitrary _)))
  simp [hp.single,t,u,e]

private theorem kernel {α : Type} [Fintype α] [Nonempty L] [Nonempty δ]
    (A : Format X α)
    (w : S → α → δ → K) (c : α → L → K)
    (hw : ∀ s a b, A.eqAt (x s) a b → w s a = w s b)
    (hc : ∀ a b, A.eqAt o a b → c a = c b) :
    p.eval (star o x L δ) (fun i => ∑ a, c a i.1 * ∏ s, w s a (i.2 s))
      ≤ p.eval A (fun _ => 1) := by
  let B := star o x L δ
  let u (j : Option S) (z : α × (L × (S → δ))) : K :=
    j.elim (c z.1 z.2.1) (fun s => w s z.1 (z.2.2 s))
  have hu (j) : ∃ y, ∀ a b, (A.prod B).eqAt y a b → u j a = u j b := by
    cases j with
    | none =>
      refine ⟨o, fun a b h => ?_⟩
      simp [u, hc _ _ h.1,h.2.1 (by simp)]
    | some s =>
      refine ⟨x s, fun a b h => ?_⟩
      simp [u, hw s _ _ h.1,h.2.2 s (by simp)]
  let t (_ : α) := (1:K)
  let b (_ : L × (S → δ)) := (1:K)
  have k := reweight hp (A.prod B) (fun i => t i.1 * b i.2) u hu univ
  rw [hp.prod, price_base hp, add_zero] at k
  simp only [Fintype.prod_option,u,Option.elim_none, Option.elim_some,t,b,mul_one] at k
  refine le_trans ?_ k
  simp_rw [←finsum_eq_sum_of_fintype]
  exact hp.of_restricts (.discard rfl A B _)


omit hp
section
variable {Z β : Type} [Fintype β]
  (v : Bool × S → L → δ → K)
  (m : Bool × S → β → δ → K)

omit [Fintype L] [Fintype δ] in
private theorem factor
    (l : L) (f : Equiv.Perm S) (c : S → K)
    (dot : ∀ s i j, c s * (∑ b, m (false,f s) b i * m (true,s) b j)
      = v (false,f s) l i * v (true,s) l j)
    (j : Bool × S → δ) :
    (∏ s, c s) * ∑ b : S → β, ∏ t : Bool × S,
        m t (b (if t.1 then f t.2 else t.2)) (j t)
      = ∏ t, v t l (j t) := by
  have pair (u : Bool × S → K) :
      (∏ t, u t) = ∏ s, (u (false,s) * u (true, f.symm s)) := by
    rw [Fintype.prod_prod_type,Fintype.prod_bool,prod_mul_distrib,
      Equiv.prod_comp _ (fun s => u (true,s)), mul_comm]
  simp_rw [pair]
  simp only [Bool.false_eq_true, ite_false, ite_true, Equiv.apply_symm_apply]
  let a (s : S) (b : β) :=
    m (false,s) b (j (false,s)) * m (true,f.symm s) b (j (true, f.symm s))
  rw [← Fintype.prod_sum a, ← Equiv.prod_comp f.symm c, ← prod_mul_distrib]
  refine prod_congr rfl (fun s _ => ?_)
  simpa [a] using dot (f.symm s) (j (false,s)) (j (true,f.symm s))

include hp

private theorem decode {α : Type} [Fintype α] [Nonempty L] [Nonempty δ]
    (A : Format X α) (e : α ≃ L × (S → β))
    (y : Bool × S → X) (f : L → Equiv.Perm S)
    (ho : ∀ a b, A.eqAt o a b → (e a).1 = (e b).1)
    (hl : ∀ s a b, A.eqAt (y (false,s)) a b → (e a).2 s = (e b).2 s)
    (hr : ∀ s a b, A.eqAt (y (true,s)) a b →
      (e a).2 (f (e a).1 s) = (e b).2 (f (e b).1 s))
    (dot : ∀ l s, ∃ c, ∀ i j, c * (∑ b, m (false,f l s) b i * m (true,s) b j)
      = v (false,f l s) l i * v (true,s) l j) :
    p (broadcast o y v) ≤ p.eval A (fun _ => 1) := by
  choose d hd using dot
  let w (t : Bool × S) (a : α) :=
    m t ((e a).2 (if t.1 then f (e a).1 t.2 else t.2))
  let c (a) (l) := if (e a).1 = l then ∏ s, d l s else 0
  have hw (t a b) (h : A.eqAt (y t) a b) : w t a = w t b := by
    obtain ⟨_|_,s⟩ := t
    · simp [w,hl s _ _ h]
    · simp [w,hr s _ _ h]
  have hc (a b) (h : A.eqAt o a b) : c a = c b := by funext; simp [c,ho a b h]
  have eq (i : L × (Bool × S → δ)) :
      ∑ a, c a i.1 * ∏ t, w t a (i.2 t) = ∏ t, v t i.1 (i.2 t) := by
    rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
    simp only [c,w, Equiv.apply_symm_apply, ←mul_sum]
    simp only [ite_mul,zero_mul,sum_ite_eq',
      mem_univ,ite_true]
    exact factor v m _ _ _ (hd _) _
  simpa only [eq,broadcast,Price.eval] using kernel hp o y A w c hw hc

end

public abbrev Mask (Z : Type) := Z → Bool

variable {Z : Type}

@[expose] public def toggle (c : Z) (q : Mask Z) : Mask Z :=
  fun z => if z = c then !q z else q z

public theorem toggle_twice (c : Z) (q : Mask Z) : toggle c (toggle c q) = q := by
  funext z; by_cases h : z=c <;> simp [toggle,h]

section
variable [Fintype Z] (u : Bool → Z → δ → K)

private def mat (q : Mask Z) (i j : δ) : K :=
  ∑ z, if q z then u false z i * u true z j else 0

private def leg (q : Mask Z) : Bool → (Bool × δ) → δ → K
  | false, (false,j), i => mat u q i j
  | false, (true,k), i => if i=k then 1 else 0
  | true, (false,k), j => if k=j then 1 else 0
  | true, (true,i), j => -mat u q i j

private theorem dot (c : Z) (q : Mask Z) :
    ∃ r, ∀ i j, r * ∑ b, leg u (toggle c q) false b i * leg u q true b j
      = u false c i * u true c j := by
  refine ⟨if q c then -1 else 1, fun i j => ?_⟩
  rw [Fintype.sum_prod_type, Fintype.sum_bool,add_comm]
  simp [leg]
  split <;>
    (rw [← sub_eq_add_neg, mat, mat, ←sum_sub_distrib, sum_eq_single c]
     · simp_all [toggle]
     · intro z _ hz; simp [toggle,hz]
     · simp)

end

include hp

public theorem mask_le {α : Type} [Fintype α] [Nonempty L] [Nonempty δ]
    (A : Format X α) (e : α ≃ L × (S → Bool × δ))
    (y : Bool × S → X) (f : L → Equiv.Perm S)
    (ho : ∀ a b, A.eqAt o a b → (e a).1 = (e b).1)
    (hl : ∀ s a b, A.eqAt (y (false,s)) a b → (e a).2 s = (e b).2 s)
    (hr : ∀ s a b, A.eqAt (y (true,s)) a b →
      (e a).2 (f (e a).1 s) = (e b).2 (f (e b).1 s))
    [Fintype Z] (sym : Bool × S → L → Z) (q : S → Mask Z)
    (u : S → Bool → Z → δ → K)
    (hs : ∀ l s, sym (false,f l s) l = sym (true,s) l)
    (hq : ∀ l s, q (f l s) = toggle (sym (true,s) l) (q s))
    (hu : ∀ l s, u (f l s) = u s) :
    p (broadcast o y (fun t l => u t.2 t.1 (sym t l))) ≤ p.eval A (fun _ => 1) := by
  apply decode hp o _ (fun t => leg (u t.2) (q t.2) t.1) A e y f ho hl hr
  intro l s
  simp only [hs,hq,hu]
  exact dot ..

end OAI.NumberTheory.Langlands.Tensor.Branching
