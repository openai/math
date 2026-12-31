module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Cell
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Player
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSides
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMixSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap

/-!
# Detecting the specialized jet against piecewise cylinder models

If modeled well by a cylinder on a phase cell, use window tensor ranks for the
model intersection. The resulting signal property adds over cells using splitting
on the given cut; no need splitting of the jet itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B B' : Box L} {w : ℝ} {C : R.Bundle} {Y : C.Cut}

namespace Player

variable (h : r.Player C Y)
include h

local notation "S₀" => r.S B w
local notation "T" => C.tensor (r.S B w)
local notation "col" => AF.sub (tLeft C.gen)
local notation "cyl" => AF.sub (tRight (Bundle.gen (r.S B w)))
local notation "J" => r.arrayJet B w C Y

variable [LengthComplete R.G]
variable {p : Nat.Primes} {a b ε : ℝ} {N : Sb (r.win B w p a b)} {s t : Set G}

local notation "Jₚ" => P.sp p a b (C.tensor (r.S B w)) (r.arrayJet B w C Y)
local notation "colₚ" => Place.rgt (P.place p) a b C (r.S B w)
local notation "Φ" => r.column B w p a b

/- Desired intersection bound on phase s in the output. -/
omit [LengthComplete R.G] in
def Signal (_h : r.Player C Y) (N : Sb (r.win B w p a b)) (ε : ℝ) (s : Set G) : Prop :=
  rk Y * rk (N ⊓ Φ s) - rk (Jₚ ⊓ colₚ (N ⊓ Φ s)) ≤ rk (Φ s) * ε

variable (hp : p ∈ r.motion.retained)
include hp

omit [LengthComplete R.G] in
lemma signal (z)
    (fit : dist (J ⊓ col (r.cell B w s)) (cyl (h.model z) ⊓ col (r.cell B w s)) ≤
      rk (r.cell B w s) * ε) : h.Signal N ε s := by
  let U := N ⊓ Φ s
  let V := r.cell B w s
  let F := h.model z
  let M := (P.place p).lft a b C S₀ (P.sp p a b C F)
  have va := h.ready.valid.places
  have := va.spec hp
  have money : rk (colₚ U ⊓ M) = rk Y * rk U :=
    ((P.spec p).rk_rgt_inf_sp a b C S₀ (h.model_rat z) U).trans
      (congrArg (· * rk U) (h.model_rank z))
  have base : F.tensor V ≤ cyl F ⊓ col V := by
    rw [← Sb.tensor_top, ← Sb.top_tensor]
    exact le_inf (Sb.tensor_mono le_rfl le_top) (Sb.tensor_mono le_top le_rfl)
  have le : colₚ U ⊓ M ≤ P.sp p a b T (cyl F ⊓ col V) := by
    refine le_trans ?_ (va.sp_mono hp a b T base)
    rw [PrimePlaces.sp, Specialization.sp_tensor]
    exact le_inf inf_le_right (inf_le_left.trans ((P.place p).rgt_mono a b C S₀ inf_le_right))
  calc
    rk Y * rk U - rk (Jₚ ⊓ colₚ U) ≤ gap (colₚ U ⊓ M) Jₚ := by
      rw [← money, gap]
      exact sub_le_sub_left (rk_mono (le_inf inf_le_right
        (inf_le_left.trans inf_le_left))) _
    _ ≤ gap (P.sp p a b T (cyl F ⊓ col V)) (P.sp p a b T (J ⊓ col V)) :=
      (gap_mono_left le _).trans (gap_anti_right (va.sp_mono hp a b T inf_le_left) _)
    _ ≤ _ := (va.gap_sp hp _ _ _ _ _).trans (by
      rw [column, va.rk_sp hp,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((gap_le_rdist ..).trans ((rdist_comm ..).le.trans fit))
        (le_max_right ..))

variable (ab : a ≤ b)
include ab

lemma seat_top : r.Seated B w p a b ⊤ := by
  rw [← h.ready.valid.places.sp_top hp a b S₀]
  exact h.ready.spec_seat hp ab (h.ready.splits_top B w)

lemma split (n : r.Seated B w p a b N) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    rk (N ⊓ Φ (s ∩ t)) + rk (N ⊓ Φ (s ∩ tᶜ)) = rk (N ⊓ Φ s) := by
  rw [h.ready.column_inter hp ab hs ht, h.ready.column_inter hp ab hs ht.compl,
    ← inf_assoc, ← inf_assoc]
  have dis := h.ready.disjoint (B := B) (w := w) hp ab ht
  have both := h.seat_top (B := B) (w := w) hp ab ht
  rw [Meter.Binary, top_inf_eq, top_inf_eq] at both
  have seatS : r.Seated B w p a b (Φ s) :=
    h.ready.spec_seat hp ab (h.ready.mask_splits _ _ (pane hs))
  rw [← rk_sup_add_rk_inf,
    (n ht).inf (seatS ht) ⟨dis,codisjoint_iff.mpr both⟩,
    (dis.mono inf_le_right inf_le_right).eq_bot,rk_sb_bot,add_zero]

lemma signal_join (n : r.Seated B w p a b N) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (l : h.Signal N ε (s ∩ t)) (r' : h.Signal N ε (s ∩ tᶜ)) :
    h.Signal N ε s := by
  let x u := Jₚ ⊓ colₚ (N ⊓ Φ u)
  have le {u} (hu : MeasurableSet u) : x (s ∩ u) ≤ x s ∧ x (s ∩ u) ≤ colₚ (Φ u) := by
    unfold x
    rw [h.ready.column_inter hp ab hs hu, ← inf_assoc]
    have mono := (P.place p).rgt_mono a b C S₀
    exact ⟨inf_le_inf le_rfl (mono inf_le_left),inf_le_right.trans (mono inf_le_right)⟩
  have sum : rk (x (s ∩ t)) + rk (x (s ∩ tᶜ)) ≤ rk (x s) := by
    have dis : Disjoint (colₚ (Φ t)) (colₚ (Φ tᶜ)) := by
      rw [disjoint_iff, ← Place.rgt_inf, (h.ready.disjoint hp ab ht).eq_bot, Place.rgt_bot]
    rw [← rk_sup_add_rk_inf, (dis.mono (le ht).2 (le ht.compl).2).eq_bot, rk_sb_bot,add_zero]
    exact rk_mono (sup_le (le ht).1 (le ht.compl).1)
  have cost := h.split (B := B) (w := w) hp ab (h.seat_top hp ab) hs ht
  simp only [top_inf_eq] at cost
  refine (sub_le_sub_left sum _).trans ?_
  rw [← h.split hp ab n hs ht, ← cost, mul_add, add_mul, add_sub_add_comm]
  exact add_le_add l r'

end Player

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
