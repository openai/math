module

public import OAI.NumberTheory.ShaFiniteness.Base
public import OAI.NumberTheory.ShaFiniteness.Flags.Balanced

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

structure Packet (u : Param) where
  m : Reg (u.Box × u.Γ)
  b : Reg (Fin u.r)
  disj : Disjoint m.bits b.bits

namespace Packet
variable {u : Param} (p : Packet u)

def tag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (w : TapeBits) : u.Γ :=
  OAI.NumberTheory.ShaFiniteness.tag q e (p.m w).1 (p.m w).2 (p.b w)

def full : Reg ((u.Box × u.Γ) × Fin u.r) := p.m.prod p.b p.disj

/-- All addresses occupied by the packet. -/
abbrev bits : Finset ℕ := p.full.bits

lemma bits_eq : p.bits = p.m.bits ∪ p.b.bits := rfl

lemma m_subset : p.m.bits ⊆ p.bits := Finset.subset_union_left

lemma b_subset : p.b.bits ⊆ p.bits := Finset.subset_union_right

lemma full_apply (w : TapeBits) : p.full w = (p.m w, p.b w) := rfl

lemma tag_dep (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) : DependsOn (p.tag q e) p.bits := by
  intro x y hxy
  have h := p.full.dep hxy
  rw [full_apply, full_apply, Prod.mk.injEq] at h
  rw [tag, tag, h.1, h.2]

/-- Change the offset register into the tag. -/
def retag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) :
    ((u.Box × u.Γ) × Fin u.r) ≃ u.Box × (u.Γ × Fin u.r) where
  toFun r := (r.1.1, OAI.NumberTheory.ShaFiniteness.tag q e r.1.1 r.1.2 r.2, r.2)
  invFun s := ((s.1, s.2.1 - OAI.NumberTheory.ShaFiniteness.tag q e s.1 0 s.2.2), s.2.2)
  left_inv := by intro r; simp [OAI.NumberTheory.ShaFiniteness.tag]
  right_inv := by intro s; simp [OAI.NumberTheory.ShaFiniteness.tag]

lemma balanced_retag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) :
    Balanced (fun w => ((p.m w).1, p.tag q e w, p.b w)) :=
  p.full.balanced.equiv (retag q e)

lemma balanced_tag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) : Balanced (p.tag q e) :=
  (p.balanced_retag q e).snd.fst

lemma exists_subset (u : Param) {I : Set ℕ} (hI : I.Infinite) :
    ∃ p : Packet u, ↑p.bits ⊆ I := by
  obtain ⟨b, hb⟩ := Reg.exists_subset ((Nat.card_fin u.r).trans u.r_eq) hI
  have hm : ∃ n : ℕ, Nat.card (u.Box × u.Γ) = 2 ^ n := by
    rw [Nat.card_prod, u.card_Γ, Param.Box, Nat.card_fun, Nat.card_fin, Nat.card_fin,
      u.D_dyadic, u.W_dyadic, ← pow_mul, ← pow_mul, ← pow_add]
    exact ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := Reg.exists_subset hm.choose_spec (hI.sdiff b.bits.finite_toSet)
  refine ⟨⟨m, b, Finset.disjoint_left.mpr (fun _ hi => (hm hi).2)⟩, ?_⟩
  rw [bits_eq, Finset.coe_union]
  exact Set.union_subset (hm.trans Set.sdiff_subset) hb

instance : Nonempty (Packet u) := ⟨(exists_subset u Set.infinite_univ).choose⟩

lemma exists_disjoint (u : Param) (S : Finset ℕ) : ∃ p : Packet u, Disjoint p.bits S := by
  obtain ⟨p, hp⟩ := exists_subset u S.finite_toSet.infinite_compl
  exact ⟨p, Finset.disjoint_left.mpr (fun _ hi => hp hi)⟩

lemma exists_family (u : Param) (ι : Type*) [Countable ι] {I : Set ℕ} (hI : I.Infinite) :
    ∃ p : ι → Packet u, Pairwise (fun i j => Disjoint (p i).bits (p j).bits) ∧
      ∀ i, ↑(p i).bits ⊆ I := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (ι × ℕ)
  let f (i : ι) (n : ℕ) := ((hI.natEmbedding I) (e (i, n))).1
  have inj {i j : ι} {n m} (h : f i n = f j m) : i = j ∧ n = m :=
    Prod.mk.inj <| he <| (hI.natEmbedding I).injective <| Subtype.ext h
  choose p hp using fun (i : ι) => exists_subset u (Set.infinite_range_of_injective
    (f := f i) (fun _ _ h => (inj h).2))
  refine ⟨p, ?_, fun i => (hp i).trans ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨n, rfl⟩ := hp i hx
    obtain ⟨m, h⟩ := hp j hx'
    exact hij (inj h.symm).1
  · rintro _ ⟨_, rfl⟩
    exact Subtype.property _

end Packet
end OAI.NumberTheory.ShaFiniteness
