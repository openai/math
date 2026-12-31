module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Access
public import OAI.NumberTheory.Langlands.GradeAccess.GradeAccessSlot

/-!
# Reading slots through flatness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open ArithmeticIntersections Mixed
open scoped Ac

open Filter
open Combinatorics.Langlands.GradeLimit

/-- A slot read, respecting bins and their histogram. Used one index at
a time, with ambient box `X`, expected slot mass `m`, histogram `k`. -/
structure SlotAt {L N : Type*} [CompleteLattice L] [Ranked L]
    [CompleteLattice N] [Ranked N] {n : ℕ}
    (c m : ℝ) (X : L) (F : Fin (n+1) → L)
    (k : Fin (n+1) → ℝ) (a : RankStair n N) (r : N → L) : Prop where
  prob : rk (⊤ : N) = 1
  rank (y) : c * rk (r y) = m * rk y
  sup (y z) : r (y ⊔ z) = r y ⊔ r z
  top : r ⊤ = X
  le (j) : r (a j) ≤ F j
  hist (j) : rk (a j) = k j

/-- A slot read passing through flat boxes yields a valid slot access. -/
theorem slotOK_of_flat {I : Type*} {U : UFrame I} {n : I → ℕ}
    {L N : I → Type*} {M : Type*}
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    [∀ i, CompleteLattice (N i)] [∀ i, Ranked (N i)] [∀ i, CutOK (N i)]
    [CompleteLattice M] [Ranked M] [CutOK M]
    {f : ∀ i, RankStair (n i) (L i)} {c : I → ℝ}
    {a : ∀ i, RankStair (n i) (N i)} {r : ∀ i, N i → L i}
    {g : GradeAccess L M} {X : ∀ i, L i} {x : g.Raw} {y : M}
    {m : ℝ} {k : ∀ i, Fin (n i + 1) → ℝ}
    (hg : g.Valid U f c) (hm : 0 < m)
    (hx : g.gut X = x) (hy : g.Read X y)
    (hs : ∀ᶠ i in U.f, SlotAt (c i) m (X i) (f i) (k i) (a i) (r i))
    (hf : Tendsto (fun i =>
        ∑ j, (c i * rk (X i ⊓ f i j) - k i j * m)) U.f (nhds 0)) :
    g.SlotOK U a x y r := by
  subst x
  have hr : rk (g.gut X) = m := by
    refine tendsto_nhds_unique (hg.tendsto_rk X) ((tendsto_const_nhds (x := m)).congr' ?_)
    filter_upwards [hs] with i hi
    rw [← hi.top, hi.rank, hi.prob, mul_one]
  refine hg.slot hy (hr.trans_ne hm.ne') (hg.congr (hs.mono fun i hi => hi.top)) ?_ ?_
  · rw [hr]
    exact hs.mono fun i hi => ⟨hi.rank, hi.sup, hi.le⟩
  · refine hf.congr' ?_
    filter_upwards [hs] with i hi
    rw [excess, hi.top, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_sub, hi.rank, hi.hist, mul_comm m]

variable {I : Type} {A : I → Base} {V : ∀ i, View (A i)} {B : Base}
    {N : I → Type*}

namespace Target

open Combinatorics.Langlands

variable (Y : Target V B)

abbrev drySlot [B.R.Coherent] (w D) (r : ∀ i, N i → (V i).Cut w) :
    GradeAccess N (RankUnit (Y.finalBox w D)) :=
  (Y.dryAccess w).slot (Y.box w D) _ r

abbrev aperture (w p a b D) := Y.sp w p a b (Y.finalBox w D)

abbrev wetSlot [B.R.Complete] (w p a b D) (r : ∀ i, N i → (V i).Win w p a b) :
    GradeAccess N (RankUnit (Y.aperture w p a b D)) :=
  (Y.wetAccess w p a b).slot (Y.aperture w p a b D) _ r

end Target

namespace Transmission

variable [∀ i, CompleteLattice (N i)] [∀ i, Ranked (N i)] [∀ i, CutOK (N i)]
  {U : UFrame I} {S : Source V} {Y : Target V B} (h : Transmission U S Y)
  {w : ℝ} {D : Box 0.54}
  {s : ∀ i, RankStair (S.n i) (N i)}

include h

theorem drySlot [∀ i, (A i).R.Coherent] [B.R.Coherent]
    {r : ∀ i, N i → (V i).Cut w} (hw : D.mass < w)
    (hs : ∀ᶠ i in U.f, SlotAt (V i).c D.mass ((V i).box w D)
      (S.stair w i) (S.k i) (s i) (r i)) :
    (Y.dryAccess w).SlotOK U s (Y.box w D) (Y.finalBox w D) r := by
  have hw' := (D.mass_pos.trans hw).le
  exact slotOK_of_flat (h.dryAccess hw') D.mass_pos rfl (h.dryBox hw' D) hs (h.dryFlat D hw)

theorem wetSlot [∀ i, (A i).R.Complete] [B.R.Complete]
    {p : Nat.Primes} {a b : ℝ} {r : ∀ i, N i → (V i).Win w p a b}
    (hw : D.mass < w) (hab : a < b)
    (hs : ∀ᶠ i in U.f, SlotAt (V i).c (Arith.width a b * D.mass)
      ((V i).sp w p a b ((V i).box w D))
      (fun j => (V i).sp w p a b (S.stair w i j))
      (S.k i) (s i) (r i)) :
    (Y.wetAccess w p a b).SlotOK U s (Y.aperture w p a b D) (Y.aperture w p a b D) r := by
  have hw' := (D.mass_pos.trans hw).le
  obtain ⟨f, hg, hf⟩ := h.wetAccess hw' p a b
  have hy := h.wetBox hw' p a b D
  have hm : 0 < Arith.width a b := (sub_pos.mpr hab).trans_le (le_max_left ..)
  apply slotOK_of_flat hg (k := S.k) (mul_pos hm D.mass_pos) hy hy
  · filter_upwards [hs] with i hi
    have he : (f i).toFun = _ := funext (hf i)
    rw [he]
    exact hi
  · simpa only [hf] using (h.wetFlat D hw p a b)

end Transmission

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
