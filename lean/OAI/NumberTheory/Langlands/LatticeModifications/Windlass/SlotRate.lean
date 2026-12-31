module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.RecipeSet
public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Infinite
public import OAI.NumberTheory.Langlands.LatticeModifications.Arrangement.Profile

/-!
# This request is a valid slot width pricing each virtual jump

Here a slot can have chosen leg names, as with `Arrangement`.
The matching of actual steps with `g.stroke` under these names
is needed to apply `full_fee` for the determinant interpretation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

open AG Wall Wall.Shape

variable {Leg : Type} {n : ℕ} {E : Type}

/-- Player for any order on an arrangement's layout. -/
lemma player_panel (a : PanelData) (p : ℕ) (l : List Leg) [Fintype Leg] (pp : 0 < p) :
    Nonempty (Player (a.clock n Leg) p l) :=
  player_exists _ _ _ pp fun _ => show (1 : Fin 5) ≠ (1 : Fin 5).rev by decide

lemma list_leg (A : Arrangement n E Leg) :
    List.ofFn A.legEquiv = A.order := by
  apply List.ext_get
  · simp [A.length_profile]
  · simp [A.legEquiv_apply]

lemma panel_name (A : Arrangement n E Leg) :
    Sum.map A.legEquiv id = (A.panelEquiv : A.profile.Panel → _) :=
  rfl

namespace RecipeSet

variable {R : Roster} {I : Type} [DecidableEq I] [Fintype I]
  {w : Weights R.n R.E I} (g : RecipeSet Leg w)
  (S : Shape R) (s : R.I) (e : (S.profile s).Leg → Leg)
  (h : g.Lengths (S.profile s).m)

lemma slot_width (hh : g.Band R.p (List.ofFn e) h) :
    S.SlotWidth s (g.pitch h ∘ Sum.map e id) := by
  let a : PanelData := { m := (S.profile s).m, dim := (S.profile s).dim }
  have v := g.pitch_range (a.clock R.n Leg) hh
  exact ⟨fun _ => v.pos _, fun _ _ lt => List.pairwise_ofFn.mp v.pairwise lt,
    fun _ _ => v.spread ..⟩

lemma slot_price :
    S.slotPrice s (g.pitch h ∘ Sum.map e id) =
      (∑ i, ∑ j, h.1 (e i) j • EPicR.cls ((g.recipe (e i)).char S s i j).line) +
      (∑ i, ((h.2 i).2 - (h.2 i).1) • S.auxClass s i) := by
  rw [slotPrice_eq, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  rw [Function.comp_apply, Sum.map_inl, pitch, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, mul_smul, Recipe.price]

end RecipeSet

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
