module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inversion.TrimFamily
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inversion.Greedy
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Inverting a row

`invert`: if a finite family of pencils generates a large image
jointly even after robust trims, there is a uniformly finite family
of columns exhibiting it up to error. Uses rotor Hall in the opposite
direction and greedy rank increments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inversion

open scoped Ac

variable {B : Bench} {H : Heart} {e : B.Eye H} (w : e.Power)
variable {ι : Type*} [Fintype ι] {W : ι → H.C} {Y : ι → B.N} {A : H.C}
variable (f : ∀ i, Mor (w.T (W i) (Y i)) A)

/-- Row rank hypothesis. -/
def Robust (η b : ℝ) : Prop :=
  ∀ {E} (_ : B.rank E = 1) {P : ι → B.N} (p : ∀ i, Mor (P i) (Y i ⊗ₒ E)),
    (∀ i, len H.C (e.eval (Y i ⊗ₒ E)) - (len H.C).rk (e.eval.map (p i)) ≤ η) →
    b ≤ (len H.C).rk (bipro.desc fun i => w.T.insert (p i) (f i))

variable {δ η b : ℝ}

/-- Suppose for every rank-one carrier E and passive trim family p with
deficit ≤ η per component the joint image after inserting p has length
at least b. Then n columns per component (from the observed unit) suffice
before trimming to get joint image of length at least b−ε.

All bounds in absolute length units; homogeneous. -/
theorem invert (r : Ready w) (hf : Robust w f η b)
    (hd : 0 < δ) (hdη : 2*δ ≤ η)
    {ε : ℝ} (he : Fintype.card ι * (2*δ) ≤ ε)
    {n : ℕ} (hn : b - ε ≤ n * δ) :
    ∃ a : ∀ j : ι × Fin n, Mor (e.eval (tUnit B.N)) (W j.1),
    b - ε ≤ (len H.C).rk (bipro.desc fun j => w.T.map (a j) (aid (Y j.1)) ≫ₐ f j.1) := by
  rw [← min_eq_left hn]
  let ℓ := len H.C
  apply greedy ℓ (fun i a => w.T.map a (aid (Y i)) ≫ₐ f i) (fun _ => 0)
  intro S h
  by_contra! k
  have ht (i) : Thin w (f i ≫ₐ S.proj) δ := by
    intro a
    rw [← Mor.seq_assoc]
    exact (k i a).le
  obtain ⟨E,hE,t⟩ := obstructions w r hd _ ht
  unfold Trimmed at t
  choose P p hp l using t
  let g := bipro.desc fun i => w.T.insert (p i) (f i)
  have low : b ≤ ℓ.rk g := hf hE p (fun i => (hp i).trans hdη)
  have hi : ℓ.rk (g ≫ₐ w.T.map S.proj (aid E)) ≤ ε := by
    unfold g
    rw [bipro.desc_seq]
    refine (rank_desc_le_sum ..).trans ((Finset.sum_le_sum (g := fun _ => 2*δ)
      (fun i _ => by rw [← insert_comp_right]; exact l i)).trans ?_)
    simpa using he
  have l1 := ℓ.le_rk_seq_add g (w.T.map S.proj (aid E))
  have l2 := ℓ.ker_add_rk S.proj
  rw [Sb.ker_proj] at l2
  rw [rk_map w _ hE, (w.rotorSpec r.coherent).len, hE, mul_one] at l1
  linarith only [l1,l2,h,hi,low]

/-- To verify robustness it suffices to lower bound any row through p:
select the indices with repetition and precompose p (possibly using a
second carrier D). -/
theorem through_le (co : w.T.Coherent)
    {E D : B.N} {P : ι → B.N} (p : ∀ i, Mor (P i) (Y i ⊗ₒ E))
    {κ : Type*} [Finite κ] {Q : κ → B.N} (s : κ → ι)
    (q : ∀ j, Mor (Q j) (P (s j) ⊗ₒ D)) (h : B.rank D = 1) :
    (len H.C).rk (bipro.desc fun j =>
      w.T.insert (q j ≫ₐ p (s j) ▷ₐ D ≫ₐ (tAssoc ..).hom) (f (s j))) ≤
    (len H.C).rk (bipro.desc fun i => w.T.insert (p i) (f i)) := by
  let g i := w.T.insert (p i) (f i)
  have step (i) :
      w.T.insert (p i ▷ₐ D ≫ₐ (tAssoc ..).hom) (f i) =
      (w.T.assoc ..).inv ≫ₐ w.T.map (g i) (aid D) ≫ₐ (w.T.assoc ..).hom := by
    rw [insert_extend w.T _ _ co, IsoA.inv_hom_seq]
  have leg (i) :
      w.T.map (g i) (aid D) =
      w.T.map (bipro.incl _ i) (aid D) ≫ₐ w.T.map (bipro.desc g) (aid D) := by
    exact (congrArg (w.T.right D).map (bipro.incl_desc g i).symm).trans
      ((w.T.right D).map_seq ..)
  rw [← rk_map w (bipro.desc g) h, ← (len H.C).rk_seq_monic
    (w.T.map (bipro.desc g) (aid D)) (w.T.assoc ..).hom_monic]
  apply (len H.C).rk_le_of_range_le
  refine desc_le_iff.mpr fun j => ?_
  rw [insert_pre, step, leg, Mor.seq_assoc (w.T.map (bipro.incl ..) _)]
  exact (Mor.range_seq_le ..).trans ((Mor.range_seq_le ..).trans (Mor.range_seq_le ..))

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inversion
