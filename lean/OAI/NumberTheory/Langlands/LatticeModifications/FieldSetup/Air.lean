module

public import OAI.NumberTheory.Langlands.LatticeModifications.Garland
import OAI.NumberTheory.Langlands.LatticeModifications.TrajSpan
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Unary palettes: filling, mass-span and length separation -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Pie Digit

private lemma strictPairs {p : Nat.Primes} {n : ℕ} {lo hi : Fin n → ℝ}
    (h : ∀ i, lo i < hi i) (hpair : ∀ i j, i < j → hi i < lo j)
    (hend : ∀ i j, hi i < lo j + logP p) :
    (Round.ofPairs p lo hi).Good p ∧
      ∀ w, 0 < ((Round.ofPairs p lo hi).slab p w).length := by
  refine ⟨Round.good_ofPairs _ _ _ (fun _ => (h _).le)
    (fun _ _ l => (hpair _ _ l).le) (fun _ _ => (hend _ _).le), fun w => sub_pos.mpr ?_⟩
  rcases w with ⟨i,_|_⟩|_
  · change hi i < (Round.ofPairs p lo hi).left i.succ
    rcases Round.next_cut p lo hi i with ⟨j, hj, e⟩|⟨j,e⟩
    · rw [e]; exact hpair _ _ hj
    · rw [e]; exact hend _ _
  · simpa [Round.slab] using h i
  · exact lt_add_of_pos_right _ (logP_pos p)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {ss : Finset Bool} {ι : Type}
    {G : Garland a ss ι} {p : Nat.Primes}

lemma QuakeShape.pairs_strict (a : S.QuakeShape) {s t}
    (hc : S.clock.auxCap.val ≤ logP p)
    (ht : S.clock.Strict (a.order s) t) (hs : S.clock.Spread (logP p) t)
    (k) :
    (a.round p s t k).Good p ∧
      ∀ w : a.Horizon s k, 0 < (a.slab p s t w).length := by
  cases k with
  | none =>
    apply strictPairs
    · intro i
      exact ht.basic.mono (.inl ((a.arr s).legEquiv i))
        (by decide : (1 : Fin 5) < 3)
    · intro i j hij
      exact ((a.arr s).order_pairwise _).mp ht.pairwise i j hij (3 : Fin 5) (1 : Fin 5)
    · intro i j
      exact (sub_lt_iff_lt_add'.mp
        (hs ((a.arr s).legEquiv i) (3 : Fin 5) ((a.arr s).legEquiv j) (1 : Fin 5)))
  | some k =>
    apply strictPairs
    · intro i
      exact ht.basic.mono (.inr k) (by decide : (0 : Fin 2) < 1)
    · intro (i : Fin 1) (j : Fin 1) hij; exact (hij.ne (Subsingleton.elim ..)).elim
    · intro i j
      exact sub_lt_iff_lt_add'.mp ((ht.basic.aux k).trans_le hc)

namespace Garland

lemma full_pos (G : Garland a ss ι) {f : ι → ℝ} (hf : ∀ i, 0 < f i) (k) :
    0 < G.full f k :=
  div_pos (hf _) (by exact_mod_cast Fintype.card_pos)

namespace Good

variable (h : G.Good p)
include h

lemma atom_onto (x : G.marks.Atom) : ∃ k w, G.atom k w = x := by
  refine G.marks.casesAtom x ?_ ?_
  · intro s b
    obtain ⟨i, rfl⟩ := h.onto s
    exact fun w => ⟨(i,b,none), w, rfl⟩
  · intro hn
    cases hn

lemma cuts (i b v) :
    (a.round p (G.side i) (S.clock.variantColor (G.color i) v) b).Good p ∧
      ∀ w, 0 < (G.slab p (i,b,v) w).length :=
  a.pairs_strict h.cap_ok ((h.ordered i).1.variantColor v) ((h.ordered i).2.variantColor v) b

lemma cover (k) : Slab.Cover p (G.slab p k) := (h.cuts ..).1.cover

lemma length_pos (k w) : 0 < (G.slab p k w).length := (h.cuts ..).2 w

lemma mass_pos (k w) : 0 < (G.slab p k w).mass :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (sub_pos.mp (h.length_pos k w)))

lemma hope_pos [Fintype ι] {y : G.Socket → ℝ} (hy : ∀ k, 0 < y k)
    (x) : 0 < G.hope p y x := by
  classical
  rw [hope_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, exposure, Finset.sum_apply, point_eq]
  have nn k w :
      0 ≤ (G.slab p k w).mass * (Pi.single (G.atom k w) 1 : G.marks.Atom → ℝ) x := by
    refine mul_nonneg (h.mass_pos ..).le ?_
    by_cases hx : x = G.atom k w <;> simp [hx]
  obtain ⟨k,w,e⟩ := h.atom_onto x
  refine Finset.sum_pos'
    (fun _ _ => mul_nonneg (hy _).le (Finset.sum_nonneg (fun _ _ => nn ..)))
    ⟨k, Finset.mem_univ _, mul_pos (hy _) (Finset.sum_pos'
      (fun _ _ => nn ..) ⟨w, Finset.mem_univ _, ?_⟩)⟩
  simpa [e] using h.mass_pos k w

lemma separate {C : Option S.clock.Aux → Type*} [∀ b, AddCommGroup (C b)]
    [∀ b, Module ℝ (C b)] {f : (x : G.marks.Atom) → C x.1}
    (hf : ∀ k, (∑ w, (G.slab p k w).length • f (G.atom k w) : C k.2.1) = 0) (x) :
    f x = 0 := by
  obtain ⟨⟨i,b,v⟩, w, rfl⟩ := h.atom_onto x
  let g : a.Horizon (G.side i) b → C b := fun w => f (G.atom (i,b,v) w)
  have hz : g = 0 :=
    (a.variant_wiggles p _ b (h.ordered i).1.basic).separate_length
      (fun v' => (h.cuts i b v').1) (fun v' => hf (i,b,v'))
  exact congrFun hz w

lemma hope_onto [Fintype ι] : Function.Surjective (G.hope p) := by
  classical
  let M := LinearMap.range (G.hope p)
  let f := M.mkQ
  have e (k) : f (G.exposure p k) = 0 := by
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    exact ⟨Pi.single k 1, mix_single ..⟩
  simp only [exposure, map_sum, map_smul] at e
  have mem (x) : point x ∈ M := by
    obtain ⟨⟨i,b,v⟩, w, rfl⟩ := h.atom_onto x
    have hz : (fun w => f (point (G.atom (i,b,v) w))) = 0 :=
      (a.variant_wiggles p _ b (h.ordered i).1.basic).separate_mass
        (fun v' => (h.cuts i b v').1) (fun v' => e (i,b,v'))
    exact (Submodule.Quotient.mk_eq_zero _).mp (congrFun hz w)
  intro z
  change z ∈ M
  rw [show z = ∑ x, z x • point x by
    ext a
    simp [Finset.sum_apply, point_eq, Pi.single_apply]]
  exact Submodule.sum_mem _ (fun _ _ => M.smul_mem _ (mem _))

end Good

set_option backward.isDefEq.respectTransparency.types false in
lemma tally_full [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (G : Garland a ss ι) (p) (f) (z : G.marks.Atom → V) :
    tally z (G.hope p (G.full f)) =
      ∑ i, f i • ∑ b, ∑ w,
        (a.slab p (G.side i) (G.color i) w).mass • z (G.marks.usual (G.side i) b w) := by
  rw [tally_hope, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  let n : ℝ := Fintype.card S.clock.Variant
  let x := fun w => z (G.marks.usual (G.side i) b w)
  change ∑ v, (f i / n) • ∑ w, (a.slab p (G.side i)
    (S.clock.variantColor (G.color i) v) w).mass • x w = _
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.smul_sum, Finset.smul_sum (r := f i)]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  rw [← Finset.sum_smul, a.variant_mass, smul_smul, ← mul_assoc,
    div_mul_cancel₀ _ hn.ne', smul_smul]

end Garland
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
