module

public import OAI.NumberTheory.Langlands.ExReg
public import OAI.NumberTheory.Langlands.Ac.Size
import OAI.NumberTheory.Langlands.AF.Resolves.Lift
import OAI.NumberTheory.Langlands.FullSub.AbelFullSub
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Size bound on exact completion

In an arbitrary exact completion we can restrict objects: start with the image,
add a zero and close under biproducts and kernels/cokernels. For the arrow bound
use that every object admits a cover.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open Cardinal
open scoped Ac

variable {κ : Cardinal.{0}} {A B : Type}

public theorem Ac.mk_sigma_le {B : A → Type} (hκ : ℵ₀ ≤ κ) (ha : #A ≤ κ)
    (hb : ∀ x, #(B x) ≤ κ) : #(Σ x, B x) ≤ κ := by
  rw [mk_sigma]
  exact (sum_le_mk_mul_iSup _).trans
    (mul_le_of_le hκ ha (ciSup_le' hb))

private theorem prod_le (hκ : ℵ₀ ≤ κ) (ha : #A ≤ κ) (hb : #B ≤ κ) :
    #(A × B) ≤ κ := by
  rw [mk_prod, lift_id, lift_id]
  exact mul_le_of_le hκ ha hb

private theorem union_le (hκ : ℵ₀ ≤ κ) {s t : Set A}
    (hs : #s ≤ κ) (ht : #t ≤ κ) : #(s ∪ t : Set A) ≤ κ :=
  (mk_union_le ..).trans (add_le_of_le hκ hs ht)

private theorem iUnion_le (hκ : ℵ₀ ≤ κ) (ha : #A ≤ κ)
    {s : A → Set B} (hs : ∀ x, #(s x) ≤ κ) :
    #(⋃ x, s x) ≤ κ :=
  (mk_iUnion_le _).trans (mul_le_of_le hκ ha (ciSup_le' hs))

variable {C D : Ac.{0}} [Abel D]

public theorem AF.Resolves.mor_size {i : AF C D} (hi : i.Resolves)
    (hκ : ℵ₀ ≤ κ) (hc : C.SizeLE κ) (X Y : D) :
    #(Mor X Y) ≤ κ := by
  obtain ⟨A, p, hp⟩ := hi.cover X
  obtain ⟨B, q, hq⟩ := hi.cover Y
  let T := Σ W : C, Mor W A × Mor W B
  have h (f : Mor X Y) : ∃ t : T, (i.map t.2.1).Epic ∧
      i.map t.2.2 ≫ₐ q = i.map t.2.1 ≫ₐ p ≫ₐ f := by
    obtain ⟨W, e, g, he, hg⟩ := hi.refine hq (p ≫ₐ f)
    exact ⟨⟨W, e, g⟩, he, hg⟩
  choose t he hg using h
  have ht : Function.Injective t := by
    intro f g h
    apply hp.cancel.mp
    apply (he f).cancel.mp
    rw [← hg, h, hg]
  exact (mk_le_of_injective ht).trans
    (Ac.mk_sigma_le hκ hc.obj fun _ => prod_le hκ (hc.mor ..) (hc.mor ..))

private def step (s : Set D) : Set D :=
  s ∪ ⋃ (x : s) (y : s) (f : Mor x.val y.val), {bip x.val y.val, f.ker.obj, f.range.quot}

private def chain (s : Set D) : ℕ → Set D
  | 0 => s
  | n+1 => step (chain s n)

private def close (s : Set D) : Set D := ⋃ n, chain s n

private theorem subset_close (s : Set D) : s ⊆ close s :=
  Set.subset_iUnion (chain s) 0

private theorem closed {s : Set D} {X Y : D} (f : Mor X Y)
    (hx : X ∈ close s) (hy : Y ∈ close s) :
    {bip X Y, f.ker.obj, f.range.quot} ⊆ close s := by
  have hm : Monotone (chain s) :=
    monotone_nat_of_le_succ fun _ => Set.subset_union_left
  obtain ⟨m, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨n, hy⟩ := Set.mem_iUnion.mp hy
  intro z hz
  apply Set.mem_iUnion.mpr
  refine ⟨max m n + 1, Or.inr ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨⟨_, hm (le_max_left ..) hx⟩, ⟨_, hm (le_max_right ..) hy⟩, f, hz⟩

private theorem close_size (hκ : ℵ₀ ≤ κ) (hm : ∀ X Y : D, #(Mor X Y) ≤ κ)
    {s : Set D} (hs : #s ≤ κ) : #(close s) ≤ κ := by
  apply iUnion_le hκ (by simpa)
  intro n
  induction n with
  | zero => exact hs
  | succ n ih =>
    refine union_le hκ ih (iUnion_le hκ ih fun x => iUnion_le hκ ih fun y =>
      iUnion_le hκ (hm ..) fun f => le_trans ?_ hκ)
    exact Set.Countable.le_aleph0 (by simp)

private def small (i : AF C D) : FullSub D where
  mem X := X ∈ close (insert 0 (Set.range i.obj))
  zero := subset_close _ (Set.mem_insert ..)
  add hx hy := closed (0 : Mor _ _) hx hy (by simp)

private instance (i : AF C D) : (small i).Stable :=
  (small i).stable_of_chosen
    (fun f hx hy => closed f hx hy (by simp))
    (fun f hx hy => closed f hx hy (by simp))

private theorem small_mem (i : AF C D) (X : C) : (small i).mem (i X) :=
  subset_close _ (Set.mem_insert_of_mem _ ⟨X, rfl⟩)

private theorem restrict (P : FullSub D) [P.Stable] {i : AF C D}
    (hi : i.Resolves) (h : ∀ X, P.mem (i X)) :
    (P.lift i h).Resolves where
  full _ _ f := hi.full f
  faithful _ _ _ _ he := hi.faithful he
  sub {X Y} f hf := by
    obtain ⟨Z, ⟨e⟩⟩ := hi.sub (P.incl.map f) hf
    exact ⟨Z, ⟨P.liftIso e⟩⟩
  cover Y := by
    obtain ⟨X, f, hf⟩ := hi.cover (P.incl Y)
    exact ⟨X, P.liftMor f, hf⟩

/-- Exact completion respecting any infinite cardinal bound. -/
public theorem Covers.Regular.exists_completion [ExRegAPI] {S : Covers C} (h : S.Regular) :
    ∃ (D : Ac.{0}) (_ : Abel D) (i : AF C D), i.Resolves ∧
      (∀ {X Y} (f : Mor X Y), (i.map f).Epic ↔ S.cov f) ∧
      ∀ κ, ℵ₀ ≤ κ → C.SizeLE κ → D.SizeLE κ := by
  obtain ⟨D, _, i, hi, he⟩ := ExRegAPI.exists_completion h
  refine ⟨(small i).cat, inferInstance, _, restrict _ hi (small_mem i), fun f => he f, ?_⟩
  intro κ hκ hc
  have hm := hi.mor_size hκ hc
  refine ⟨?_, fun X Y => hm X.1 Y.1⟩
  exact close_size hκ hm (mk_insert_le.trans (add_le_of_le hκ
    (mk_range_le.trans hc.obj) (one_lt_aleph0.le.trans hκ)))

end OAI.NumberTheory.Langlands
