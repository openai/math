module

public import OAI.NumberTheory.Langlands.Fock.Lane
public import Mathlib.Basic.Denumerable

/-!
Coherent partitions of countable reserve lanes.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Stock.Router

open Fock Fock.Lane

variable {a b c : Grade}

private def fallback (ha : a.Nonempty) : ℕ ≃ a × ℕ := by
  have : Nonempty (↥a) := ⟨⟨_,ha.choose_spec⟩⟩
  letI := (nonempty_encodable (↥a)).some
  letI := (nonempty_denumerable (↥a × ℕ)).some
  exact (Denumerable.eqv _).symm

private def code₂ (i : Lane) (n : ℕ) : ℕ :=
  Equiv.natSumNatEquivNat (i.elim (fun _ => .inl n) (fun _ => .inr n))

private def code (a : Grade) (w : a × ℕ) : ℕ :=
  if a.card = 1 then w.2 else code₂ w.1.1 w.2

open Classical in
private def addr (ha : a.Nonempty) : ℕ ≃ a × ℕ :=
  if h : Function.Bijective (code a) then (Equiv.ofBijective _ h).symm else fallback ha

private theorem code_addr (ha : a.Nonempty) (h : Function.Bijective (code a)) (n : ℕ) :
    code a (addr ha n) = n := by
  rw [addr, dite_eq_left h]
  exact (Equiv.ofBijective _ h).apply_symm_apply _

private theorem addr_single (i : Lane) (ha : ({i} : Grade).Nonempty) (n : ℕ) :
    addr ha n = (⟨i, by simp⟩, n) := by
  refine Prod.ext (Subtype.ext (Finset.mem_singleton.mp (addr ha n).1.2)) ?_
  have h : Function.Bijective (code {i}) := by
    constructor
    · intro x y e
      refine Prod.ext (Subtype.ext ((Finset.mem_singleton.mp x.1.2).trans
        (Finset.mem_singleton.mp y.1.2).symm)) ?_
      simpa [code] using e
    · exact fun k => ⟨(⟨i,by simp⟩,k),by simp [code]⟩
  simpa [code] using code_addr ha h n

def incl (ha : a.Nonempty) (h : a ⊆ b) : ℕ ↪ ℕ :=
  let f : a ↪ b :=
    ⟨fun i => ⟨i.1, h i.2⟩, fun _ _ e => Subtype.ext (congrArg (fun j : ↥b => j.1) e)⟩
  ((addr ha).toEmbedding.trans (f.prodMap (.refl _))).trans
    ((addr (ha.mono h)).symm.toEmbedding)

private theorem addr_incl (ha : a.Nonempty) (h : a ⊆ b) (i : ℕ) :
    addr (ha.mono h) (incl ha h i) =
    (⟨(addr ha i).1.1, h (addr ha i).1.2⟩, (addr ha i).2) :=
  Equiv.apply_symm_apply ..

theorem trans (ha : a.Nonempty) (h : a ⊆ b) (k : b ⊆ c) :
    (incl ha h).trans (incl (ha.mono h) k) = incl ha (h.trans k) := by
  ext i
  apply (addr (ha.mono (h.trans k))).injective
  rw [Function.Embedding.trans_apply, addr_incl, addr_incl, addr_incl]

theorem disjoint (ha : a.Nonempty) (hb : b.Nonempty)
    (h : a ⊆ c) (k : b ⊆ c) (d : Disjoint a b) :
    Disjoint (Set.range (incl ha h)) (Set.range (incl hb k)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, e⟩
  replace e := congrArg (addr (ha.mono h)) e
  rw [addr_incl, addr_incl] at e
  have ee : (addr hb j).1.1 = (addr ha i).1.1 := congrArg (fun t : ↥c × ℕ => t.1.1) e
  exact Finset.disjoint_left.mp d (addr ha i).1.2 (ee ▸ (addr hb j).1.2)

private theorem code_both (i j : ℕ) (w : ↥(both (i,j)) × ℕ) :
    code _ w = code₂ w.1.1 w.2 := by
  rw [code, ite_eq_right]
  change (Finset.disjSum {i} {j}).card ≠ 1
  simp

private theorem bij_both (i j : ℕ) : Function.Bijective (code (both (i,j))) := by
  constructor
  · rintro ⟨⟨p,hp⟩,n⟩ ⟨⟨q,hq⟩,m⟩ e
    rw [code_both, code_both] at e
    have m' (r) (hr : r ∈ both (i,j)) : r = .inl i ∨ r = .inr j :=
      ((both_cut i j).mem.mp hr).imp Finset.mem_singleton.mp Finset.mem_singleton.mp
    unfold code₂ at e
    replace e := Equiv.natSumNatEquivNat.injective e
    rcases m' _ hp with rfl | rfl <;> rcases m' _ hq with rfl | rfl <;>
      simp at e <;> simp [e]
  · intro n
    obtain ⟨n|n, rfl⟩ := Equiv.natSumNatEquivNat.surjective n
    · refine ⟨(⟨.inl i,(both_cut i j).left (Finset.mem_singleton_self _)⟩,n), ?_⟩
      rw [code_both]; rfl
    · refine ⟨(⟨.inr j,both_mem i j⟩,n), ?_⟩
      rw [code_both]; rfl

private theorem incl_side (k : Lane) (i j : ℕ)
    (ha : ({k} : Grade).Nonempty) (h : {k} ⊆ both (i,j)) (n : ℕ) :
    incl ha h n = code₂ k n := by
  calc
    _ = code _ (addr (ha.mono h) (incl ha h n)) :=
      (code_addr _ (bij_both i j) _).symm
    _ = code₂ k n := by rw [code_both, addr_incl, addr_single]

theorem incl_left (i j n : ℕ) :
    incl (Finset.singleton_nonempty _) (both_cut i j).left n =
    Equiv.natSumNatEquivNat (.inl n) :=
  incl_side (.inl i) i j _ _ _

theorem incl_right (i j n : ℕ) :
    incl (Finset.singleton_nonempty _) (both_cut i j).right n =
    Equiv.natSumNatEquivNat (.inr n) :=
  incl_side (.inr j) i j _ _ _

end OAI.NumberTheory.Langlands.Stock.Router
