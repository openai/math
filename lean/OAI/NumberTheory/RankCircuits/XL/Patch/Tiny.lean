module
public import OAI.NumberTheory.RankCircuits.XL.Iw.Depth

/-! Tiny submodules. -/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL.Patch
open Module (End)
open Iw

def Tiny (X : Type) (n : ℕ) : Prop := Finite X ∧ Nat.card X ≤ n

namespace Tiny

variable {X Y ι : Type} {m n : ℕ}

theorem of_fin (h : Finite X) : Tiny X (Nat.card X) := ⟨h, le_rfl⟩

theorem mono (h : Tiny X m) (hm : m ≤ n) : Tiny X n := ⟨h.1, h.2.trans hm⟩

theorem pos [Nonempty X] (h : Tiny X m) : 0 < m := by
  have := h.1
  exact Nat.card_pos.trans_le h.2

theorem pull (h : Tiny X m) (f : Y → X) (hi : Function.Injective f) : Tiny Y m := by
  have := h.1
  exact ⟨Finite.of_injective _ hi, (Nat.card_le_card_of_injective f hi).trans h.2⟩

theorem fn [Finite ι] (h : Tiny X m) : Tiny (ι → X) (m ^ Nat.card ι) := by
  have := h.1
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_fun]
  exact Nat.pow_le_pow_left h.2 _

theorem prod (hx : Tiny X m) (hy : Tiny Y n) : Tiny (X × Y) (m * n) := by
  have := hx.1
  have := hy.1
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_prod]
  exact Nat.mul_le_mul hx.2 hy.2

variable {p : Nat.Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
variable {M N K : Submodule ℤ_[p] H}

theorem of_le (h : Tiny N m) (hs : M ≤ N) : Tiny M m :=
  h.pull (fun x => ⟨x.val, hs x.property⟩) (fun _ _ e => Subtype.ext (congrArg (fun z : N => z.val) e))

theorem zero (h : ∀ x ∈ M, x = 0) : Tiny M 1 := by
  have : Subsingleton M := ⟨fun x y => Subtype.ext ((h _ x.property).trans (h _ y.property).symm)⟩
  exact ⟨inferInstance, by simp⟩

theorem partition (hx : Tiny X m) (hk : Tiny K n) (f : M → X)
    (h : ∀ x y, f x = f y → x.val - y.val ∈ K) :
    Tiny M (m * n) := by
  refine (hx.prod hk).pull (fun x => (f x, ⟨_, h x _ Function.apply_invFun_apply.symm⟩)) ?_
  intro x y e
  rw [Prod.mk.injEq] at e
  have hc := congrArg Subtype.val e.2
  change x.val - (Function.invFun f (f x)).val = y.val - (Function.invFun f (f y)).val at hc
  rw [e.1, sub_left_inj] at hc
  exact Subtype.ext hc

theorem step (hn : Tiny N m) (hk : Tiny K n) (f : End ℤ_[p] H)
    (moves : ∀ x ∈ M, f x ∈ N) (detect : ∀ x ∈ M, f x = 0 → x ∈ K) :
    Tiny M (m * n) :=
  hn.partition hk (fun x => ⟨_, moves _ x.property⟩) (fun x y e =>
    detect _ (M.sub_mem x.property y.property) (by
      rw [map_sub, sub_eq_zero]; exact congrArg (fun z : N => z.val) e))

theorem finite_depth {D : ι → End ℤ_[p] H} [Finite ι] (hM : Holds D M)
    (fin : Finite (M ⊓ chill D 1 : Submodule ℤ_[p] H)) (d : ℕ) :
    Finite (M ⊓ chill D d : Submodule ℤ_[p] H) := by
  induction d with
  | zero => exact (zero (M := M ⊓ chill D 0) (fun _ hx => cool_zero_iff.mp hx.2)).1
  | succ d ih =>
    refine ((of_fin ih).fn.partition (M := M ⊓ chill D (d+1)) (of_fin fin) (fun x i =>
      ⟨letter D i x.val, hM.hit _ x.property.1,
        (mem_chill.mp x.property.2).hit i⟩) ?_).1
    intro x y e
    refine ⟨M.sub_mem x.property.1 y.property.1, cool_one_iff.mpr fun i => ?_⟩
    have := congrArg Subtype.val (congrFun e i)
    rw [map_sub, sub_eq_zero]
    exact this

theorem slope {D : ι → End ℤ_[p] H} (hk : Tiny K n)
    (f : End ℤ_[p] H) (moves : ∀ x ∈ M, f x ∈ M)
    (detect : ∀ x ∈ M, f x = 0 → x ∈ K)
    (down : ∀ d x, Cool D (d+1) x → Cool D d (f x)) (d : ℕ) :
    Tiny (M ⊓ chill D d : Submodule ℤ_[p] H) (n^d) := by
  induction d with
  | zero => rw [pow_zero]; exact zero (fun _ hx => cool_zero_iff.mp hx.2)
  | succ d ih =>
    rw [pow_succ]
    exact ih.step hk f (fun _ hx => ⟨moves _ hx.1, down _ _ hx.2⟩)
      (fun _ hx => detect _ hx.1)

end Tiny

variable {p : Nat.Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H] {ι : Type}
variable {M : Submodule ℤ_[p] H} {J : ι → End ℤ_[p] H}

structure Feather (J : ι → End ℤ_[p] H) (M : Submodule ℤ_[p] H) : Prop where
  holds : Holds J M
  pair : ∀ i j, Commute (J i) (J j)
  fixed : ∀ i, ∀ x ∈ M, J i (J i x - x) = J i x - x

noncomputable def fixedPart (J : ι → End ℤ_[p] H) (M : Submodule ℤ_[p] H) : Submodule ℤ_[p] H :=
  M ⊓ ⨅ i, LinearMap.ker (J i - 1)

theorem mem_fixedPart {x : H} :
    x ∈ fixedPart J M ↔ x ∈ M ∧ ∀ i, J i x = x := by
  simp [fixedPart, sub_eq_zero]

namespace Feather

private theorem induction_aux (P : Submodule ℤ_[p] H → ℕ → Prop)
    (step : ∀ N K e, P K e → ∀ f : End ℤ_[p] H,
      (∀ x ∈ N, f x ∈ K) → (∀ x ∈ N, f x = 0 → x ∈ K) → P N (2 * e))
    (h : Feather J M) (l : List ι)
    (base : P (M ⊓ ⨅ i ∈ l, LinearMap.ker (J i - 1)) 1) :
    P M (2 ^ l.length) := by
  classical
  induction l generalizing M with
  | nil => simpa using base
  | cons i l ih =>
    let K := M ⊓ LinearMap.ker (J i - 1)
    have hk : Feather J K := by
      refine ⟨fun j x hx => ⟨h.holds j hx.1, ?_⟩, h.pair, fun j x hx => h.fixed j x hx.1⟩
      have he : (J i - 1) x = 0 := hx.2
      change (J i - 1) (J j x) = 0
      rw [← End.mul_apply, ← ((h.pair j i).sub_right
        (Commute.one_right _)).eq, End.mul_apply, he, map_zero]
    have hb : P K (2 ^ l.length) := by
      apply ih hk
      convert base using 1
      ext
      simp [K, and_assoc]
    rw [List.length_cons, pow_succ']
    refine step M K _ hb (J i - 1) (fun x hx => ⟨M.sub_mem (h.holds i hx) hx, ?_⟩)
      (fun _ hx h0 => ⟨hx, h0⟩)
    exact sub_eq_zero.mpr (h.fixed i x hx)

variable [Fintype ι]

theorem tiny {m} (h : Feather J M) (ht : Tiny (fixedPart J M) m) :
    Tiny M (m ^ (2 ^ Fintype.card ι : ℕ)) := by
  rw [← Finset.card_univ, ← Finset.length_toList]
  exact induction_aux (fun N e => Tiny N (m ^ e)) (fun _ _ e hyp f hf hg => by
    rw [two_mul, pow_add]
    exact hyp.step hyp f hf hg) h _
    (by simpa [fixedPart] using ht)

theorem killed (n : ℕ) (h : Feather J M)
    (ht : ∀ x ∈ fixedPart J M, p.val ^ n • x = 0) :
    ∀ x ∈ M, p.val ^ (n * 2 ^ Fintype.card ι) • x = 0 := by
  rw [← Finset.card_univ, ← Finset.length_toList]
  refine induction_aux (fun N e => ∀ x ∈ N, p.val ^ (n * e) • x = 0) ?_ h _
    (by simpa [fixedPart] using ht)
  intro N K e hyp f hf hg x hx
  rw [two_mul, mul_add, pow_add, mul_smul]
  exact hyp _ (hg _ (N.nsmul_mem hx _) (by rw [map_nsmul]; exact hyp _ (hf x hx)))

end Feather
end OAI.NumberTheory.RankCircuits.XL.Patch
