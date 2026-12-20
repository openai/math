module

public import Mathlib.GroupTheory.OrderOfElement

/-!
# Counting torsion

An elementary saturation lemma. Suppose `f : A → B` has finite kernel, multiplication
by n is surjective on A, and B[n] is finite of size at most that of A[n]. Then `range f`
contains all the n-power torsion of B.
-/

public section

namespace SAV

open Function

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

lemma card_ker_comp (f : A →+ B) (g : B →+ C) (hf : Surjective f) :
    Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card g.ker := by
  change Nat.card (g.ker.comap f) = _
  rw [← AddSubgroup.relIndex_bot_left,
    ← AddSubgroup.relIndex_mul_relIndex _ _ _ bot_le (f.ker_le_comap g.ker),
    AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_ker,
    AddSubgroup.map_comap_eq_self_of_surjective hf]

local notation "T(" G ", " n ")" => AddMonoidHom.ker (nsmulAddMonoidHom (α := G) n)

/-- Passing to the quotient by a finite subgroup preserves the torsion number,
in n-divisible groups. -/
lemma card_torsion_eq (f : A →+ B) (hf : Surjective f) (hker : Finite f.ker)
    {n : ℕ} (hn : Surjective (n • · : A → A)) :
    Nat.card T(B, n) = Nat.card T(A, n) := by
  have h : (nsmulAddMonoidHom n).comp f = f.comp (nsmulAddMonoidHom n) :=
    AddMonoidHom.ext fun x ↦ (map_nsmul f n x).symm
  apply mul_left_cancel₀ (show Nat.card f.ker ≠ 0 from Nat.card_pos.ne')
  rw [← card_ker_comp f _ hf, h, card_ker_comp _ f hn, mul_comm]

/-- Saturation criterion via counting torsion. -/
lemma pow_torsion_le_range (f : A →+ B) (hker : Finite f.ker)
    {n : ℕ} (hn : Surjective (n • · : A → A))
    (hfin : Finite T(B, n)) (h : Nat.card T(B, n) ≤ Nat.card T(A, n))
    (m : ℕ) : T(B, n ^ m) ≤ f.range := by
  have h₁ : T(B, n) ≤ f.range := by
    rw [← card_torsion_eq _ f.rangeRestrict_surjective (by rwa [f.ker_rangeRestrict]) hn] at h
    let i : T(f.range, n) → T(B, n) := fun b ↦
      ⟨b.val.val, congrArg Subtype.val (show n • b.val = 0 from b.property)⟩
    have hi : Injective i := by
      intro _ _ heq
      exact Subtype.ext (Subtype.ext (congrArg (fun z : T(B, n) ↦ z.val) heq))
    intro b hb
    obtain ⟨x, hx⟩ := (hi.bijective_of_nat_card_le h).surjective ⟨b, hb⟩
    have heq : x.val.val = b := congrArg Subtype.val hx
    exact heq ▸ x.val.property
  induction m with
  | zero =>
    intro b hb
    rw [show b = 0 by simpa using (show (n ^ 0) • b = 0 from hb)]
    exact f.range.zero_mem
  | succ m ih =>
    intro b hb
    change (n ^ m.succ) • b = 0 at hb
    rw [pow_succ, mul_smul] at hb
    obtain ⟨a, ha⟩ := ih hb
    obtain ⟨x, rfl⟩ := hn a
    have : n • (b - f x) = 0 := by rw [smul_sub, ← map_nsmul, ha, sub_self]
    rw [← sub_add_cancel b (f x)]
    exact f.range.add_mem (h₁ this) ⟨x, rfl⟩

lemma pow_torsion_le_sup_ker (f : A →+ B) {H : AddSubgroup A}
    (hker : Finite ↥(H ⊓ f.ker)) {n : ℕ} (hn : Surjective (n • · : H → H))
    (hfin : Finite T(f.range, n)) (h : Nat.card T(f.range, n) ≤ Nat.card T(H, n))
    (m : ℕ) : T(A, n ^ m) ≤ H ⊔ f.ker := by
  let g := f.rangeRestrict.comp H.subtype
  have hg : Finite g.ker := by
    let i : g.ker → ↥(H ⊓ f.ker) := fun x ↦
      ⟨x.1.1, x.1.2, congrArg Subtype.val (show g x.1 = 0 from x.2)⟩
    exact Finite.of_injective i fun _ _ e ↦ Subtype.ext (Subtype.ext
      (congrArg (fun z : ↥(H ⊓ f.ker) ↦ z.val) e))
  intro x hx
  have : (n ^ m) • f.rangeRestrict x = 0 := by
    rw [← map_nsmul, show (n ^ m) • x = 0 from hx, map_zero]
  obtain ⟨y, hy⟩ := pow_torsion_le_range g hg hn hfin h m this
  refine AddSubgroup.mem_sup.mpr ⟨y.val, y.property, x - y.val, ?_, add_sub_cancel _ _⟩
  change f (x - y.val) = 0
  rw [map_sub, show f y.val = f x from congrArg Subtype.val hy, sub_self]

lemma sup_eq_top_of_divisible (hdiv : ∀ n : ℕ, 0 < n → Surjective (n • · : A → A))
    {H K L : AddSubgroup A} (h : H ⊔ K = ⊤) (hL : L.relIndex K ≠ 0) :
    H ⊔ L = ⊤ := by
  refine top_unique (fun x _ ↦ ?_)
  obtain ⟨y, rfl⟩ := hdiv _ (Nat.pos_of_ne_zero hL) x
  obtain ⟨z, hz, w, hw, rfl⟩ := AddSubgroup.mem_sup.mp
    (show y ∈ H ⊔ K from h.symm ▸ AddSubgroup.mem_top y)
  exact AddSubgroup.mem_sup.mpr ⟨_, H.nsmul_mem hz (L.relIndex K), _,
    L.nsmul_relIndex_mem hw, (smul_add _ _ _).symm⟩

/-- Equivariant projections for two complementary subgroups up to isogeny. -/
lemma exists_projections {H K : AddSubgroup A} (hsup : H ⊔ K = ⊤)
    (hinf : Finite ↥(H ⊓ K)) :
    ∃ (f : A →+ H) (g : A →+ K) (n : ℕ), 0 < n ∧
      (∀ x, (f x).val + (g x).val = n • x) ∧
      ∀ (a : A →+ A) (b : H →+ H) (c : K →+ K),
        (∀ y, (b y).val = a y.val) → (∀ z, (c z).val = a z.val) →
        ∀ x, f (a x) = b (f x) ∧ g (a x) = c (g x) := by
  let n := Nat.card ↥(H ⊓ K)
  let s := H.subtype.coprod K.subtype
  have hs : Surjective s := by
    intro x
    have hx : x ∈ H ⊔ K := hsup.symm ▸ AddSubgroup.mem_top x
    obtain ⟨y, hy, z, hz, e⟩ := AddSubgroup.mem_sup.mp hx
    exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), e⟩
  have hk : s.ker ≤ T(H × K, n) := by
    rintro ⟨y, z⟩ e
    have hz : z.val = -y.val := eq_neg_of_add_eq_zero_right e
    have hy : y.val ∈ H ⊓ K := ⟨y.property, by simpa [hz] using z.property⟩
    have hny : n • y.val = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((H ⊓ K).addOrderOf_dvd_natCard hy)
    change n • (y, z) = 0
    refine Prod.ext (Subtype.ext hny) (Subtype.ext ?_)
    change n • z.val = 0
    rw [hz, smul_neg, hny, neg_zero]
  let t := s.liftOfSurjective hs ⟨_, hk⟩
  have ht (p : H × K) : t (s p) = n • p := AddMonoidHom.liftOfRightInverse_comp_apply ..
  refine ⟨(AddMonoidHom.fst _ _).comp t, (AddMonoidHom.snd _ _).comp t,
    n, Nat.card_pos, ?_, ?_⟩
  · intro x
    obtain ⟨p, rfl⟩ := hs x
    change s (t (s p)) = _
    rw [ht, map_nsmul]
  · intro a b c hb hc x
    have : t (a x) = b.prodMap c (t x) := by
      obtain ⟨p, rfl⟩ := hs x
      have : a (s p) = s (b.prodMap c p) := by
        change a (p.1.val + p.2.val) = (b p.1).val + (c p.2).val
        rw [map_add, hb, hc]
      rw [this, ht, ht, map_nsmul]
    exact Prod.ext_iff.mp this

end SAV
