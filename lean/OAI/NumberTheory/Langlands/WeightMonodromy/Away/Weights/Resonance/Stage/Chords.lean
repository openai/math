module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Resonance.Stage
import OAI.NumberTheory.Langlands.Split.SplitLength
import OAI.NumberTheory.Langlands.Panel.EvalMix

/-!
# Register estimates on mixed blocks; positive signal for mild phase
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Resonance.Stage

open Combinatorics.Langlands

set_option autoImplicit false

open Real Meter RankMotion Registers

variable {k : ℕ} {Y : Type}
    {A D : Ac.{0}} [Abel A] [Measured A] [Abel D] [Measured D] [LengthComplete D]

variable {n d : ℕ} {P : Panel (Ω k Y) A D} {obj : A}

variable [Panel.BookAPI] {I : Type} [Fintype I] (S : Split obj I)

section

variable (P)

private lemma turn_mix (e : I → Equiv.Perm (Ω k Y)) (p : I → BookPoint (Ω k Y)) :
    turn (P.splitGate S e) (P.mix S p) = P.mix S (fun i => (p i).comap (e i)) := by
  ext t : 2
  rw [turn_ge, P.mixLaw_cut, P.mixLaw_cut, P.mixedCut_splitGate]

private lemma turn_book (e : I → Equiv.Perm (Ω k Y)) (p : BookPoint (Ω k Y)) :
    turn (P.splitGate S e) (P.book obj p) = P.mix S (fun i => p.comap (e i)) := by
  rw [← P.mixLaw_const S, turn_mix]

private lemma turn_full (e : I → Equiv.Perm (Ω k Y)) :
    turn (P.splitGate S e) (full P obj) = full P obj := by
  rw [full, F, Page.point_one, turn_book]
  simp_rw [BookPoint.comap_const]
  rw [P.mixLaw_const]

private lemma play {m : ℕ} (a : Fin m → I → Amount k Y) :
    route (fun j => P.splitGate S (fun i => shift (a j i)))
        (unit P obj) (List.finRange m) =
      P.mix S (fun i => (X k Y).comap (shift (∑ j, a j i))) := by
  suffices h : ∀ l, route (fun j => P.splitGate S (fun i => shift (a j i))) (unit P obj) l =
      P.mix S (fun i => (X k Y).comap (shift ((l.map fun j => a j i).sum))) by
    rw [h]
    congr 1
  intro l
  induction l with
  | nil =>
    simp only [route, List.map_nil, List.sum_nil, shift_zero, P.mixLaw_const]
    rfl
  | cons j l ih =>
    rw [route, ih, turn_mix]
    congr 1
    funext i
    rw [List.map_cons,List.sum_cons,add_comm,shift_add]
    rfl

end

variable {B ρ ε : ℝ} [NeZero k] [Finite Y]
    (H : Stage n d B ρ ε P obj)

include H

private lemma cheap {p q : I → BookPoint (Ω k Y)}
    (h : ∀ i L, dist (P.book L (p i)) (P.book L (q i)) ^ 2 ≤
      400 * (P.book L).rate * (ε * log k)) :
    dist (P.mix S p) (P.mix S q) ≤ ρ := by
  apply le_of_sq_le_sq _ H.pos.le
  rw [P.mixLaw_dist]
  apply (Finset.sum_le_sum (fun i _ => h i _)).trans
  simp_rw [P.book_rate]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have mass : ∑ i, len A (S.block i).obj = 1 :=
    (S.len_eq (len A)).symm.trans H.norm
  rw [mass, one_mul, mul_assoc, mul_left_comm P.rate, H.rate, mul_one]
  exact H.tiny

lemma chord [Nonempty Y] (a : Fin (d+1) → I → Amount k Y)
    (ha : ∀ i, ∃ e : Equiv.Perm (ZMod k),
      1 + logSize (Set.range fun w => (∑ j, a j i w) - e w.1) ≤ ε * log k) :
    dist (route (fun j => P.splitGate S (fun i => shift (a j i)))
        (unit P obj) (List.finRange (d+1)) + unit P obj)
      (joint P obj) ≤ ρ := by
  choose e he using ha
  let q i := (Z k Y).comap (tilt Y (e i))
  have eqn : P.mix S q + unit P obj = joint P obj := by
    rw [unit, joint, ← P.mixLaw_const S, ← P.mixLaw_const S (J k Y),
      ← Score2.coneAdd_eq]
    exact P.mixLaw_add S (fun i => fuse _ (e i))
  rw [play, ← eqn]
  apply (Meter.dist_add ..).trans
  rw [dist_self, add_zero]
  apply H.cheap
  intro i L
  apply audible_dist _ (H.sparse L)
  simpa only [Finset.sum_apply] using he i

variable {V : BandID n d → Type} [∀ b, Fintype (V b)] [AddCommGroup Y]
    {c : Chart obj V} {t : Sigma V → Y → ZMod k} {s : Sigma V → Y}

private lemma cheap_jaw (hs : Mild t ε s) (i : Fin n) (j : Fin (d+1)) :
    dist (opp P obj) (turn (jaw P c t s i j) (opp P obj)) ≤ ρ := by
  rw [jaw,opp,turn_book, ← P.mixLaw_const (c (i,j))]
  apply H.cheap
  intro l L
  exact mild_dist _ (H.sparse L) _ _ (hs _)

lemma start_signal (hs : Mild t ε s) :
    n / 8 ≤ ∑ i, diag (row P c t s) (unit P obj) (joint P obj) i := by
  apply start _ H.row_norm _ _ _ _ H.full_norm _ _ split
  · intro i
    let l := List.finRange (d+1)
    let w := jaw P c t s i
    rw [← route_fix w (full P obj) l (fun _ => turn_full ..), row, route_pair, H.fit]
  · intro i
    let l := List.finRange (d+1)
    let w := jaw P c t s i
    let also := route w (opp P obj) l
    have zero : pairing also (row P c t s i) = 0 := by
      rw [pairing_comm, row, route_pair, H.off]
    rw [pairing_comm, neg_le, ← zero_sub, ← zero]
    apply ((le_abs_self _).trans (abs_pairing_sub_le ..)).trans
    rw [H.row_norm, mul_one, dist_comm]
    apply (route_near w _ l (H.cheap_jaw hs i)).trans
    simpa [l] using H.slack

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Resonance.Stage
