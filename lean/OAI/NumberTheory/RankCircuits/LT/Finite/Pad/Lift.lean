module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Trace

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

open Bin

def liftLattice (t : Flight K L) (b : L) (A : AddSubgroup (Bin K s)) :
    AddSubgroup (Bin L s) where
  carrier := {x | ∀ j < t.d, trace t (x * map s (t.deck j) (diag s b)) ∈ A}
  zero_mem' := by simp
  add_mem' hx hy j hj := by rw [add_mul, map_add]; exact A.add_mem (hx j hj) (hy j hj)
  neg_mem' hx j hj := by rw [neg_mul,map_neg]; exact A.neg_mem (hx j hj)

variable {t : Flight K L} {a b : L}
    {A : AddSubgroup (Bin K s)}

lemma job_mem_lift {x : Bin L s} (hx : x ∈ liftLattice t b A) :
    map s t.job x ∈ liftLattice t b A := by
  intro j hj
  obtain ⟨k,hk,e⟩ : ∃ k < t.d, t.deck j = t.deck (1+k) := by
    cases j with
    | zero =>
      exact ⟨t.d - 1, by omega, by rw [Nat.add_sub_of_le hj, t.deck_d, t.deck_zero]⟩
    | succ j => exact ⟨j, by omega, by rw [add_comm]⟩
  rw [e, deck_add, t.deck_one, ← map_mul, trace_job]
  exact hx k hk

lemma Crossed.mem_lift (h : Crossed t a b) {y : Bin K s} (hy : y ∈ A) :
    diag s a * map s t.i y ∈ liftLattice t b A := by
  intro j hj
  rw [mul_right_comm, trace_mul, h.trace_basis hj]
  split
  · rwa [one_mul]
  · rw [zero_mul]; exact A.zero_mem

lemma Crossed.mem_lift_deck (h : Crossed t a b) {y : Bin K s} (hy : y ∈ A) (j : ℕ) :
    map s (t.deck j) (diag s a) * map s t.i y ∈ liftLattice t b A := by
  induction j with
  | zero => rw [deck_zero]; exact h.mem_lift hy
  | succ j ih =>
    have := job_mem_lift ih
    rw [map_mul, job_fix] at this
    rwa [show j+1 = 1+j from add_comm .., deck_add, t.deck_one]

lemma Crossed.thick (h : Crossed t a b) (hA : Thick A) : Thick (liftLattice t b A) := by
  have hn : (liftLattice t b A : Set (Bin L s)) ∈ 𝓝 0 := by
    change ∀ᶠ x in 𝓝 0, ∀ j ∈ Set.Iio t.d, trace t (x * map s (t.deck j) (diag s b)) ∈ A
    refine (eventually_all_finite (Set.finite_Iio _)).mpr fun j _ => ?_
    have c := ((continuous_trace t).comp
      (continuous_id.mul_const (map s (t.deck j) (diag s b)))).tendsto 0
    simp only [Function.comp_apply,id_eq,zero_mul,map_zero] at c
    exact c hA.nhd
  refine ⟨hn, ?_⟩
  have := isCompact_iff_compactSpace.mp hA.compact
  let f (y : Fin t.d → A) := ∑ j, map s (t.deck j.val) (diag s a) * map s t.i (y j)
  have hc : Continuous f := by unfold f; fun_prop
  refine (isCompact_range hc).of_isClosed_subset
    (AddSubgroup.isClosed_of_isOpen _ (AddSubgroup.isOpen_of_mem_nhds _ hn)) fun x hx => ?_
  refine ⟨fun j => ⟨_, hx _ j.isLt⟩, ?_⟩
  have e := h.reconstruct x
  rw [← Fin.sum_univ_eq_sum_range] at e
  exact e

def Rod.lift (r : Rod t) (C : Carpet K s) : Carpet L s where
  warp := liftLattice t r.f C.warp
  weft := liftLattice t r.e C.weft
  thickWarp := r.crossed.1.thick C.thickWarp
  thickWeft := r.crossed.2.thick C.thickWeft
  dual x := by
    constructor
    · intro hx y hy
      rw [← r.crossed.2.reconstruct y, Finset.mul_sum, character_sum]
      refine Finset.prod_eq_one fun j hj => ?_
      rw [← ψ_trace t, ← mul_assoc, trace_mul]
      exact (C.dual _).mp (hx _ (Finset.mem_range.mp hj)) _ (hy _ (Finset.mem_range.mp hj))
    intro h j hj
    refine (C.dual _).mpr fun y hy => ?_
    rw [← trace_mul, ψ_trace, mul_assoc]
    exact h _ (r.crossed.2.mem_lift_deck hy _)

/-- Relations needed for surjective lattice differential. -/
structure Links (r : Rod t) (A : AddSubgroup (Bin K s))
    (D : AddSubgroup (Bin L s)) : Prop where
  job_mem {y} : y ∈ D → map s t.job y ∈ D
  lift_mem {x} : x ∈ A → diag s r.e * map s t.i x ∈ D
  cover {z} : z ∈ D → ∃ x ∈ A, ∃ y ∈ D,
    diag s r.e * map s t.i x + (map s t.job y - y) = z

lemma Crossed.links (h : Crossed t a b) (r : Rod t) (n : ℕ)
    (hn : r.e = a + n • (t.job a - a)) :
    Links r A (liftLattice t b A) := by
  have one {x : Bin K s} (hx : x ∈ A) (j : ℕ) :
      ∃ y ∈ liftLattice t b A, diag s r.e * map s t.i x + (map s t.job y - y) =
        map s (t.deck j) (diag s a) * map s t.i x := by
    induction j with
    | zero =>
      refine ⟨_, neg_mem (nsmul_mem (h.mem_lift hx) n), ?_⟩
      rw [deck_zero, hn, map_add, map_nsmul, map_sub, map_neg, map_nsmul, map_mul, job_fix,
        map_diag]
      simp only [nsmul_eq_mul]
      ring
    | succ j ih =>
      obtain ⟨y,hy,e⟩ := ih
      refine ⟨_, add_mem hy (h.mem_lift_deck hx j), ?_⟩
      rw [map_add,map_mul,job_fix,show j+1 = 1+j from add_comm .., deck_add, t.deck_one]
      linear_combination e
  refine ⟨fun h => job_mem_lift h, fun {x} hx => ?_, fun {z} hz => ?_⟩
  · obtain ⟨y,hy,e⟩ := one hx 0
    rw [eq_sub_of_add_eq e]
    exact sub_mem (h.mem_lift_deck hx 0) (sub_mem (job_mem_lift hy) hy)
  choose y hy he using fun j : Fin t.d => one (hz _ j.isLt) j
  refine ⟨_, A.sum_mem (fun j (_ : j ∈ (Finset.univ : Finset (Fin _))) => hz _ j.isLt),
    ∑ j, y j, AddSubgroup.sum_mem _ (fun j _ => hy j), ?_⟩
  rw [map_sum, Finset.mul_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  simp_rw [he]
  have e := h.reconstruct z
  rw [← Fin.sum_univ_eq_sum_range] at e
  exact e

lemma Rod.links_warp (r : Rod t) (C : Carpet K s) :
    Links r C.warp (r.lift C).warp :=
  r.crossed.1.links r 0 (by simp)

lemma Rod.links_weft (r : Rod t) (C : Carpet K s) :
    Links r C.weft (r.lift C).weft := by
  obtain ⟨n,hn⟩ := r.turn
  exact r.crossed.2.links r n hn

end Pad

end OAI.NumberTheory.RankCircuits.LT
