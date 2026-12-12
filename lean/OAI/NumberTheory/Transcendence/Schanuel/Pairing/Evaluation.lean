module

public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Lattice
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Geodesic

/-!
# Reading arithmetic terms in call books

Repackage `Term.interp` for shift, clips, tensor products and the
mesh formula. Expressions with a distinguished final clip are
especially useful for tracking a priori strip bounds through other
interpretations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term

open Circuit ShiftedLattice CAT

variable {α β γ : Type*}

section Book

variable {X : Type*} [Lattice X] [Book X]

abbrev read (f : α → X) (u : Term α) : X :=
  u.interp f (fun t x => shift x t)

lemma read_bump (f : α → X) (u : Term α) (s : ℝ) :
    (u.bump s).read f = shift (u.read f) s :=
  interp_bump f s u (fun _ _ => shift_inf ..) (fun _ _ => shift_sup ..)
    (fun _ _ => (shift_shift ..).symm)

def chain (t : ℕ → Term α) : ℕ → Term α
  | 0 => t 0
  | n+1 => (t (n+1)).sup (chain t n)

private lemma read_chain (t : ℕ → Term α) (f : α → X) (n : ℕ) :
    (chain t n).read f =
      (Finset.range (n+1)).sup' (by simp) (fun i => (t i).read f) := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    simp only [@Finset.range_add_one (n+1)]
    rw [Finset.sup'_insert (by simp), ← ih]
    rfl

def mosaic (u v : Term α) (n : ℕ) (δ : ℝ) (t : unitInterval) :=
  chain (fun i =>
    (u.bump (t * (((i:ℝ)-n) * δ))).inf (v.bump (((t:ℝ)-1) * (((i:ℝ)-n)*δ)))) (2*n)

lemma read_mosaic (u v : Term α) (n : ℕ) (δ : ℝ) (t : unitInterval) (f : α → X) :
    (u.mosaic v n δ t).read f = mesh n δ (u.read f) (v.read f) t := by
  rw [mosaic, read_chain, mesh]
  congr 1
  funext i
  exact congrArg₂ (· ⊓ ·) (read_bump ..) (read_bump ..)

def guard (o : α) (M : ℝ) (u : Term α) : Term α :=
  (u.inf (.leaf o M)).sup (.leaf o (-M))

lemma read_guard (o : α) (M : ℝ) (u : Term α) (f : α → X) :
    (u.guard o M).read f = clip (u.read f) (f o) M := rfl

def Sealed (o : α) (M : ℝ) (u : Term α) : Prop :=
  0 ≤ M ∧ ∃ v : Term α, v.guard o M = u

variable {o : α} {M N : ℝ} {u v : Term α}

lemma sealed_guard (h : 0 ≤ M) : Sealed o M (u.guard o M) := ⟨h, _, rfl⟩

lemma Sealed.strip (h : Sealed o M u) (f : α → X) :
    Strip (u.read f) (f o) M := by
  rcases h with ⟨hM, w, rfl⟩
  exact clip_strip (w.read f) _ hM

def blend (o : α) (M N δ : ℝ) (u v : Term α) (t : unitInterval) : Term α :=
  (u.mosaic v ⌈(M+N)/δ⌉₊ δ t).guard o (δ+(M+N))

lemma Sealed.blend (hu : Sealed o M u) (hv : Sealed o N v)
    {δ : ℝ} (hd : 0 < δ) (t : unitInterval) :
    Sealed o (δ+(M+N)) (Term.blend o M N δ u v t) :=
  sealed_guard (add_nonneg hd.le (add_nonneg hu.1 hv.1))

lemma dist_read_blend [MetricSpace X] [Priced X] [CAT.Space X]
    (hu : Sealed o M u) (hv : Sealed o N v)
    {δ : ℝ} (hd : 0 < δ) (t : unitInterval) (f : α → X) :
    dist ((blend o M N δ u v t).read f) (chord (u.read f) (v.read f) t) ≤ δ := by
  rw [blend, read_guard, read_mosaic]
  have su := hu.strip f
  have sv := hv.strip f
  have sm := strip_mesh hd.le ((su.trans sv.symm).mono
    ((div_le_iff₀ hd).mp (Nat.le_ceil _))) t
  have sc := (su.chord sv t).mono (show _ ≤ M + N from add_le_add
    (mul_le_of_le_one_left hu.1 (sub_le_self 1 t.property.1))
    (mul_le_of_le_one_left hv.1 t.property.2))
  rw [chord_same] at sc
  rw [(sm.trans sc).clip_eq]
  exact sm.dist_le

end Book

variable {R : Type*} [GateSystem R] {S : R → Type*}
variable [Wires S] [∀ A, Lattice (S A)] [∀ A, Book (S A)] [LatticeAction S]
variable {A B : R}

lemma read_map_run (g : A ⇝ B) (f : α → S A) (f' : β → S B) (m : α → β)
    (hm : ∀ a, run g (f a) = f' (m a)) (u : Term α) :
    (u.map m).read f' = run g (u.read f) :=
  (interp_map ..).trans (map_interp (run g) (LatticeAction.run_inf g) (LatticeAction.run_sup g)
    (fun _ _ => LatticeAction.run_shift ..) u (fun a _ => hm a)).symm

lemma read_bi_pack (f : α → S A) (g : β → S B) (p : γ → S (A ◇ B))
    (m : α → β → γ) (hm : ∀ a b, f a ⊠ g b = p (m a b))
    (u : Term α) (v : Term β) :
    (u.bi m v).read p = u.read f ⊠ v.read g := by
  induction u with
  | leaf a t =>
    have h : (v.map (m a)).read p = f a ⊠ v.read g :=
      (interp_map ..).trans (map_interp (fun x => f a ⊠ x) (LatticeAction.pack_inf _)
        (LatticeAction.pack_sup _) (fun _ _ => LatticeAction.pack_shift ..)
        v (fun b _ => hm a b)).symm
    rw [bi, read_bump, h, ← LatticeAction.shift_pack]
    rfl
  | sup u w ihu ihw =>
    rw [bi]
    exact (congrArg₂ (· ⊔ ·) ihu ihw).trans (LatticeAction.sup_pack ..).symm
  | inf u w ihu ihw =>
    rw [bi]
    exact (congrArg₂ (· ⊓ ·) ihu ihw).trans (LatticeAction.inf_pack ..).symm

lemma read_guard_map_run {o : α} {o' : β} {M N : ℝ}
    {u : Term α} (hu : Sealed o M u)
    (g : A ⇝ B) (f : α → S A) (f' : β → S B)
    (hoff : Strip (run g (f o)) (f' o') N)
    (m : α → β) (hm : ∀ a, run g (f a) = f' (m a)) :
    ((u.map m).guard o' (M+N)).read f' = run g (u.read f) := by
  rw [read_guard, read_map_run g f f' m hm]
  exact (((LatticeAction.strip_run ..).mpr (hu.strip f)).trans hoff).clip_eq

lemma read_guard_bi_pack {o : α} {o' : β} {o'' : γ} {M N : ℝ}
    {u : Term α} (hu : Sealed o M u) {v : Term β} (hv : Sealed o' N v)
    (f : α → S A) (g : β → S B) (p : γ → S (A ◇ B))
    (hc : f o ⊠ g o' = p o'')
    (m : α → β → γ) (hm : ∀ a b, f a ⊠ g b = p (m a b)) :
    ((u.bi m v).guard o'' (M+N)).read p = u.read f ⊠ v.read g := by
  rw [read_guard, read_bi_pack f g p m hm, ← hc]
  exact (LatticeAction.strip_pack (hu.strip f) (hv.strip g)).clip_eq

end OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term
