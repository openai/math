module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Dawn
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Reflect
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Slot

/-! From readings to column laws and prices. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup

namespace Lens

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {l : Label K C} {e A : Amp} {I : Finset ℤ}
  (L : Lens l e A I)
  {F : Palette l} {g : Grid e I}
  {r : Calibration A F g L.long}
  (h : Lit L.W L.t L.V L.J r)

private theorem wall_cut (s) (X : g.Col → Script A I F.Part) :
    L.cut (wall g F s X) ≤ cover L.W L.t A g s := by
  unfold cover
  rw [← L.scalar]
  exact L.slots.mono (wall_le _)

include h

private theorem assigns (a) : Assigns L.W L.t F g a (r.r a)
    (fun x => L.cut (column g F a x)) where
  mono := L.slots.mono.comp column_mono
  size x := (L.cut_size (column_fits x)).trans (r.mass _)
  scalar u := by rw [column_white]; exact L.scalar _
  part i b n := by rw [column_dot]; exact L.part (h.allows a i n) _

private theorem wall_fee {H} (hH : L.long ≤ H) (s)
    (X Y : g.Col → Script A I F.Part) :
    L.fee H (wall g F s X) (wall g F s Y) =
      ∑ a ∈ s, L.fee H (column g F a (X a)) (column g F a (Y a)) := by
  induction s using Finset.induction_on with
  | empty => simp [fee, RankPP.Window.bonus]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih, ← wall_singleton, ← wall_singleton,
      ← Finset.singleton_union, wall_union, wall_union]
    unfold fee
    rw [L.slots.sup, L.slots.sup, ← mul_add]
    exact congrArg _ (bonus_split _ (h.sep H hH _ _ (by simpa)) (L.wall_cut ..)
      (L.wall_cut ..) (L.wall_cut ..) (L.wall_cut ..))

omit h in
theorem rises : Rises L := by
  intro F ε hε
  obtain ⟨g, r, hw, h⟩ := L.readable F ε hε
  have : Nontrivial ↥I := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using L.card)
  choose P hP compat reaches using fun a => h.reading a _ (L.assigns h a)
  choose q hq using fun a => (hP a).reflects
  have dec : (Finset.univ : Finset (I → F.Part)) =
      @Finset.univ _ (@Pi.instFintype ↥I (fun _ => F.Part)
        (fun a b => Classical.propDecidable (a = b)) _ _) :=
    congrArg (@Finset.univ _) (Subsingleton.elim ..)
  refine ⟨⟨F, g, r, q, fun a => (hq a).nonneg, ?_,
    fun a o ho => reaches a o ((hq a).active _ ho), ?_, ?_⟩, rfl, hw⟩
  · intro a
    rw [dec]
    exact (hq a).sum_one
  · intro a i t
    rw [dec, ← r.ratio a]
    exact (hq a).marginal ..
  · intro H hH X Y
    dsimp only
    rw [L.wall_fee h hH, Finset.mul_sum, Finset.mul_sum]
    have col (a) := (hq a).contact ((r.duration a).trans hH) (X a) (Y a)
    have hn := L.duration.trans hH
    simp only [compat _ H hn, r.ratio, ← r.mass, column_inf] at col
    simp only [L.fee_eq hn (column_fits _) (column_fits _)]
    rw [dec]
    exact ⟨Finset.sum_le_sum (fun a _ => (col a).1), Finset.sum_le_sum (fun a _ => (col a).2)⟩

end Lens
end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
