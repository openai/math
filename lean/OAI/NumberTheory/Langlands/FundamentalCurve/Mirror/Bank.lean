module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.BankAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.GridScreen
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Grid.GridIso
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Board.BoardTensor
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.FiniteDeck
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# The deep bank

Limits of boards on the screens, up to grid isomorphism.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion
open scoped Ac

section

variable {C : Ac} [Space C]

private theorem idle_eq {G : Type} [AddCommGroup G] [Subsingleton G] {X : C}
    (a : Grid G X) : a.Related (Grid.idle G X) (.refl X) := by
  intro u f
  rw [IsoA.refl_hom, Mor.seq_aid, Mor.aid_seq, Grid.idle_move, Grid.move]
  rw [Subsingleton.elim u 0, Grid.shift_zero, Mor.seq_aid]
  exact (congrArg a.mark (show f = fun _ => f 0 from
    funext fun p => congrArg f (Subsingleton.elim p 0))).trans (a.mark_const _)

private theorem joint_congr [Tensor C]
    {d e : Type} {X X' Y Y' : C}
    {a : Grid (d → DeckMod) X} {b : Grid (e → DeckMod) Y}
    {c : Grid (d ⊕ e → DeckMod) (X ⊗ₒ Y)}
    {a' : Grid (d → DeckMod) X'} {b' : Grid (e → DeckMod) Y'}
    {c' : Grid (d ⊕ e → DeckMod) (X' ⊗ₒ Y')}
    {i : IsoA X X'} {j : IsoA Y Y'}
    (ha : a.Related a' i) (hb : b.Related b' j) (hc : c.Related c' (i.tensor j))
    (h : Joint a b c) : Joint a' b' c' := by
  intro r f g
  apply (i.tensor j).hom_isIso.cancel_left.mp
  rw [← hc, h, show (i.tensor j).hom = i.hom ⊗ₐ j.hom from rfl,
    tMap_seq_tMap, tMap_seq_tMap, ha, hb]

end

private theorem exists_board {C : Ac} [Abel C] [Measured C] [AllLengths C]
    (G : Type) [Finite G] [Nonempty G] {r : ℝ} (hr : 0 < r) :
    ∃ X : C, len C X = r ∧ Nonempty (Board G X) := by
  let := Fintype.ofFinite G
  have hp : (0 : ℝ) < Fintype.card G := by positivity
  obtain ⟨Y, hy⟩ := AllLengths.exists_len (C := C) _ (div_pos hr hp).le
  refine ⟨bipro (fun _ : G => Y), ?_, ⟨Y, .canon _⟩⟩
  rw [Length.apply_bipro, Finset.sum_const, Finset.card_univ,
    hy, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']

section

variable {I : Type} [Serre.Available.{0}] {U : UFrame I} (s : GridScreen U DeckMod)
    {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
    [Space C] [SpaceTensor C]
    {d e : Type} [Fintype d] [Fintype e]

private abbrev Seats (s : GridScreen U DeckMod) (d : Type) (X : (U.ranked (fun _ => C)).cat) :=
  ∀ i, Board (d → s.H i) (X.rep i)

variable {X Y : (U.ranked (fun _ => C)).cat}

private def seat (a : Seats s d X) : Grid (d → DeckMod) X :=
  s.grid (fun i => (a i).grid)

private theorem seat_joint (a : Seats s d X) (b : Seats s e Y) :
    Joint (seat s a) (seat s b) (seat s (fun i => (a i).tensor (b i))) := by
  intro r f g
  unfold seat
  rw [GridScreen.grid_move, GridScreen.grid_move, GridScreen.grid_move, ← ULPlan.map_tensor]
  refine ULPlan.map_congr _ _ _ (fun i => ?_)
  exact (a i).tensor_move (b i) (s.castIn i r) (f ∘ s.points i) (g ∘ s.points i)

private theorem seat_amp (a : Seats s d X) (Y) :
    (seat s (X := Y ⊗ₒ X) (fun i => (a i).amp (Y.rep i))).Related
      ((seat s a).map (tLeft Y) (linear_tLeft Y)) (.refl _) := by
  intro u f
  unfold seat
  rw [IsoA.refl_hom, Mor.aid_seq, Mor.seq_aid, Grid.map_move,
    GridScreen.grid_move, GridScreen.grid_move]
  change _ = Y ◁ₐ _
  rw [← ULPlan.map_whiskerLeft]
  exact ULPlan.map_congr _ _ _ (fun i => (a i).amp_move ..)

variable (C)

private def bank : Bank (U.ranked (fun _ => C)).cat where
  backs {d} _ {X} a := ∃ Y, ∃ (b : Seats s d Y) (i : IsoA Y X), (seat s b).Related a i

private theorem deep [AllLengths C] : (bank s C).Deep where
  grid d _ _ hr := by
    choose x hx h using fun i => exists_board (C := C) (d → s.H i) hr
    let X := (U.ranked (fun _ => C)).obj x ⟨_, Filter.Eventually.of_forall fun i => (hx i).le⟩
    let a : Seats s d X := fun i => (h i).some
    refine ⟨X, seat s a, tendsto_nhds_unique (U.ranked_transfers _ X) ?_, X, a, _, .refl _⟩
    exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun i => (hx i).symm)
  idle X := ⟨X, (fun i => ⟨X.rep i, (BiproData.single _ _).toOn⟩), _, idle_eq _⟩
  joint := by
    rintro d e _ _ X Y a b ⟨X', a', i, ha⟩ ⟨Y', b', j, hb⟩
    let c' := seat s (X := X' ⊗ₒ Y') (fun k => (a' k).tensor (b' k))
    obtain ⟨c, hc⟩ := c'.exists_related (i.tensor j)
    exact ⟨c, joint_congr ha hb hc (seat_joint s a' b'), _, _, _, hc⟩
  amp := by
    rintro d _ X a ⟨_, a', _, ha⟩ Y
    exact ⟨_, _, _, (seat_amp s a' Y).trans (ha.map _ _)⟩
  via := by
    rintro d _ X Y a ⟨_, a', _, ha⟩ e
    obtain ⟨b, h⟩ := a.exists_related e
    exact ⟨b, ⟨_, a', _, ha.trans h⟩, h⟩

end

public theorem bankAPI : BankAPI where
  «exists» := by
    intro I _ U C _ _ _ _ _ _ _ _
    obtain ⟨H, fin, member⟩ := deck_exhaust U
    exact ⟨_, deep { H, member } C⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
