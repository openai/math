module

public import OAI.NumberTheory.Langlands.Noise.Channel
public import OAI.NumberTheory.Langlands.FinLaw.Rational

/-!
# Realizing iid samples on uniform auxiliary registers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Channel

open EN Lab FinLaw

/-- Leaves of a binary tree. -/
def Slot : ℕ → Type
  | 0 => Unit
  | n+1 => Slot n ⊕ Slot n

instance (n : ℕ) : Finite (Slot n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ n ih => exact inferInstanceAs (Finite (_ ⊕ _))

variable {α β γ δ : Type}

/-- A roll produces the prescribed list distribution, using `A` as randomness. -/
structure Roll (p : α → FinLaw β) (n : ℕ) (A : Lab finiteKit) where
  out : α → A → Slot n → β
  iid (x) : (unif A).map (out x) = pi (fun _ => p x)

namespace Roll

variable {p : α → FinLaw β} {m n : ℕ} {A B : Lab finiteKit}

lemma law (R : Roll p n A) (x : α) (i : Slot n) :
    (unif A).map (fun a => R.out x a i) = p x := by
  rw [← map_map _ (R.out x) (fun y => y i), R.iid]
  exact map_eval_pi ..

lemma exists_roll [Finite α] (hp : ∀ x, (p x).IsRat) (n : ℕ) :
    ∃ A, Nonempty (Roll p n A) := by
  have h (x) : (pi (fun _ : Slot n => p x)).IsRat :=
    IsRat.pi (fun _ => hp x)
  obtain ⟨Ω, _, _, f, hf⟩ := IsRat.family_map_unif h
  exact ⟨ofFinite Ω, ⟨⟨f,hf⟩⟩⟩

def map (R : Roll p n A) {q : γ → FinLaw δ} (e : γ → α) (f : β → δ)
    (h : ∀ x, (p (e x)).map f = q x) : Roll q n A where
  out x a i := f (R.out (e x) a i)
  iid x := by
    rw [← map_map _ (R.out (e x)) (fun y i => f (y i)), R.iid, ← h]
    exact map_pi _ (fun _ => f)

def sub (R : Roll p n A) (e : Slot m → Slot n) (he : Function.Injective e) : Roll p m A where
  out x a i := R.out x a (e i)
  iid x := by
    rw [← map_map _ (R.out x) (fun y i => y (e i)), R.iid]
    exact map_reindex_pi _ e he

def left (R : Roll p (n+1) A) : Roll p n A :=
  R.sub Sum.inl Sum.inl_injective

def right (R : Roll p (n+1) A) : Roll p n A :=
  R.sub Sum.inr Sum.inr_injective

def padL (R : Roll p n A) (B : Lab finiteKit) : Roll p n (A.prod B) where
  out x a := R.out x a.1
  iid x := by
    change (unif (A × B)).map (fun a => R.out x a.1) = _
    rw [← map_map _ Prod.fst (R.out x), unif_prod, map_fst_prod, R.iid]

def padR (S : Roll p n B) (A : Lab finiteKit) : Roll p n (A.prod B) where
  out x a := S.out x a.2
  iid x := by
    change (unif (A × B)).map (fun a => S.out x a.2) = _
    rw [← map_map _ Prod.snd (S.out x), unif_prod, map_snd_prod, S.iid]

private lemma map_pair (f : A → α) (g : B → β) (h : α × β → γ) :
    (unif (A.prod B)).map (fun z => h (f z.1, g z.2)) =
    (((unif A).map f).prod ((unif B).map g)).map h := by
  rw [← map_prod, map_map, ← unif_prod]
  rfl

def join (R : Roll p n A) (S : Roll p n B) : Roll p (n+1) (A.prod B) where
  out x a := Sum.elim (R.out x a.1) (S.out x a.2)
  iid x := by
    refine (map_pair (R.out x) (S.out x)
      (Equiv.sumArrowEquivProdArrow (Slot n) (Slot n) β).symm).trans ?_
    let := Fintype.ofFinite (Slot n)
    rw [R.iid, S.iid]
    change _ = pi (fun _ : Slot n ⊕ Slot n => p x)
    ext z
    rw [map_equiv_apply, FinLaw.prod_apply, pi_apply, pi_apply, pi_apply, Fintype.prod_sum_type]
    rfl

def prod (R : Roll p n A) {q : γ → FinLaw δ} (S : Roll q n B) :
    Roll (fun x : α × γ => (p x.1).prod (q x.2)) n (A.prod B) where
  out x a i := (R.out x.1 a.1 i, S.out x.2 a.2 i)
  iid x := by
    refine (map_pair (R.out x.1) (S.out x.2)
      (Equiv.arrowProdEquivProdArrow (Slot n) (fun _ => β) (fun _ => δ)).symm).trans ?_
    let := Fintype.ofFinite (Slot n)
    rw [R.iid, S.iid]
    ext z
    rw [map_equiv_apply, FinLaw.prod_apply, pi_apply, pi_apply, pi_apply]
    simp only [FinLaw.prod_apply, Finset.prod_mul_distrib]
    rfl

lemma deterministic (f : α → β)
    (R : Roll (fun x => single (f x)) n A) (x : α) (a : A) (i) :
    R.out x a i = f x := by
  have h := map_mem (unif A) (fun a => R.out x a i) (mem_support_unif a)
  rwa [R.law x i, support_single, Finset.mem_singleton] at h

variable [Finite α] [Nonempty α]

lemma fullLaw (R : Roll p n A) :
    (unif ((ofFinite α).prod A)).map (fun z => R.out z.1 z.2) =
      (unif α).bind (fun x => pi (fun _ => p x)) := by
  change (unif (α × A)).map (fun z => R.out z.1 z.2) = _
  apply ext_expect
  intro f
  rw [expect_map, unif_prod, expect_prod, expect_bind]
  refine expect_congr _ fun x _ => ?_
  rw [← R.iid, expect_map]

lemma cellLaw (R : Roll p n A) (i : Slot n) :
    (unif ((ofFinite α).prod A)).map (fun z => R.out z.1 z.2 i) = (unif α).bind p := by
  rw [← map_map _ (fun z : (ofFinite α).prod A => R.out z.1 z.2) (fun y => y i),
    R.fullLaw, map_bind]
  simp only [map_eval_pi]

lemma match_roll (R S : Roll p n A) :
    ∃ e : Gate ((ofFinite α).prod A) ((ofFinite α).prod A),
      ∀ z, S.out (e z).1 (e z).2 = R.out z.1 z.2 :=
  exists_gate_of_map_unif (A := (ofFinite α).prod A) (B := (ofFinite α).prod A)
    (fun z => R.out z.1 z.2) (fun z => S.out z.1 z.2)
    rfl (R.fullLaw.trans S.fullLaw.symm)

variable [Finite β] [Nonempty β] (C : Channel α β)

def piece (R : Roll C n A) (i : Slot n) :
    Piece ((ofFinite α).prod A) (ofFinite β) :=
  Piece.ofUnif (fun z => R.out z.1 z.2 i) ((R.cellLaw i).trans C.balance)

lemma piece_apply (R : Roll C n A) (i : Slot n) (z) :
    piece C R i z = R.out z.1 z.2 i := rfl

end Roll

/-- Channel has rational entries. -/
def IsRat [Finite α] [Nonempty α] [Finite β] [Nonempty β] (C : Channel α β) : Prop :=
  ∀ x, (C x).IsRat

section

variable [Finite α] [Nonempty α] [Finite β] [Nonempty β]
  [Finite γ] [Nonempty γ] [Finite δ] [Nonempty δ]

lemma IsRat.prod {C : Channel α β} {D : Channel γ δ} (hc : C.IsRat) (hd : D.IsRat) :
    (C.prod D).IsRat :=
  fun x => (hc x.1).prod (hd x.2)

lemma IsRat.relabel {C : Channel α β} (hc : C.IsRat) (e : α ≃ γ) (f : β ≃ δ) :
    (C.relabel e f).IsRat :=
  fun x => (hc (e.symm x)).map f

lemma isRat_det (p : Piece (ofFinite α) (ofFinite β)) : (det p).IsRat :=
  fun _ => isRat_single _

lemma isRat_blank : (blank (α := α) (β := β)).IsRat :=
  fun _ => isRat_unif

end

end OAI.NumberTheory.Langlands.Noise.Channel
