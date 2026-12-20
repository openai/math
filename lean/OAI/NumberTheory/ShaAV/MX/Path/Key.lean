module

public import OAI.NumberTheory.ShaAV.MX.Path.Curry
public import OAI.NumberTheory.ShaAV.Taylor.Index

/-!
# Joint probe and packet truncation
-/

@[expose] public section

noncomputable section

open Finsupp

namespace SAV.MX.Path

variable {σ G : Type*} {w : σ → ℕ} {N k : ℕ}

/-- Row index for ordinary comparison matrices. -/
abbrev Row (G : Type*) (w : σ → ℕ) (N k : ℕ) :=
  (G × Taylor.idx w N) × Fin k

/-- Formal coefficient read at this row. -/
def key (x : Row G w N k) : Unit ⊕ σ →₀ ℕ :=
  (single () x.2.rev.val).sumElim x.1.2.val

/-- Packet part. -/
def packet (d : Unit ⊕ σ →₀ ℕ) : σ →₀ ℕ :=
  (sumFinsuppEquivProdFinsupp d).2

structure Visible (w : σ → ℕ) (N k : ℕ) (d : Unit ⊕ σ →₀ ℕ) : Prop where
  weight : (packet d).weight w ≤ N
  probe : d (.inl ()) < k

@[simp] lemma packet_apply (d : Unit ⊕ σ →₀ ℕ) (i : σ) :
    packet d i = d (.inr i) := rfl

@[simp] lemma key_inl (x : Row G w N k) :
    key x (.inl ()) = x.2.rev.val := by simp [key]

@[simp] lemma key_packet (x : Row G w N k) :
    packet (key x) = x.1.2.val := by ext; simp [key]

@[simp] lemma key_inr (x : Row G w N k) (i : σ) :
    key x (.inr i) = x.1.2.val i := by simp [key]


lemma key_ext {x y : Row G w N k} (hg : x.1.1 = y.1.1) (hd : key x = key y) : x = y := by
  obtain ⟨h₁,h₂⟩ := sumElim_inj.mp hd
  exact Prod.ext (Prod.ext hg (Taylor.idx.val_injective h₂))
    (Fin.rev_inj.mp (Fin.ext (single_injective () h₁)))

lemma degree_key_le (hw : ∀ i, 0 < w i) (x : Row G w N k) :
    degree (key x) ≤ k + N := by
  rw [key, sumElim_eq_add, map_add, degree_mapDomain, degree_mapDomain, degree_single]
  exact Nat.add_le_add x.2.rev.isLt.le ((Taylor.degree_le_weight hw _).trans x.1.2.property)

lemma visible_key (x : Row G w N k) : Visible w N k (key x) := by
  constructor
  · simp
  rw [key_inl]
  exact Fin.isLt _

variable {d e : Unit ⊕ σ →₀ ℕ}

lemma Visible.mono (hd : Visible w N k d) (h : e ≤ d) : Visible w N k e := by
  refine ⟨le_trans ?_ hd.1, lt_of_le_of_lt (h _) hd.2⟩
  have hp : packet e ≤ packet d := fun i => h (.inr i)
  obtain ⟨a, ha⟩ := exists_add_of_le hp
  rw [ha, map_add]
  exact Nat.le_add_right ..

lemma Visible.exists_key (hd : Visible w N k d) (g : G) :
    ∃ x : Row G w N k, x.1.1 = g ∧ key x = d := by
  exact ⟨((g, ⟨_, hd.1⟩), Fin.rev ⟨_, hd.2⟩), rfl, by
    ext (_ | _)
    · rw [key_inl, Fin.rev_rev]
    · rw [key_inr, packet_apply]⟩

end SAV.MX.Path
