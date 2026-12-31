module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Diagonal.DiagonalRaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Extension.Step
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# A new arrow

In the concrete enlargement by a diagonal, integers tending to infinity
supply arrows quantitatively far (for positive length) from all old arrows.
This remains true in the speed step, including the new arrow test
when whiskering.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Diagonal
open Filter
open scoped Ac

/-- Pairwise full distance, so at most one bad n. -/
private theorem event {C : Ac} [Abel C] [Measured C] [QLinear C]
    {X : C} (f : Mor X X) :
    ∀ᶠ n : ℕ in atTop, len _ X / 2 ≤ (len _).rk (f - n • aid X) := by
  by_cases h : ∀ n : ℕ, len _ X / 2 ≤ (len _).rk (f - n • aid X)
  · exact .of_forall h
  push Not at h
  obtain ⟨m, hm⟩ := h
  refine (eventually_gt_atTop m).mono (fun n hn => ?_)
  have b := (len _).rk_sub_le (f - m • aid X) (f - n • aid X)
  have e : n • aid X - m • aid X = (n - m) • aid X := by
    rw [sub_eq_iff_eq_add, ← add_nsmul, Nat.sub_add_cancel hn.le]
  rw [sub_sub_sub_cancel_left, e,
    Length.rk_monic _ (QLinear.isIso_nsmul_aid X _ (Nat.sub_pos_of_lt hn)).monic] at b
  linarith

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {M : Ac} [Tensor M] [Abel M] [Measured M] [TensorMeasured M]
  {S : Store} {W : Stock M S} [W.Sound] {h : W.F.Scales 1}
  (R : Stock.Step U (fun _ => W) (fun _ => h))

local notation "V" => Extension.V (enlarge R)

/-- A family of integers as an enlarged arrow. -/
def scalar (n : I → ℕ) (X : M) : (V).arr X X :=
  entry R (fun i => n i • aid (W.F X))

theorem scalar_supported (n : I → ℕ) (X : M) :
    (V).stored.Supports ⊥ (scalar R n X) := by
  have h (k : ℕ) : W.stored.Supports ⊥ (k • aid (W.F X)) := by
    induction k with
    | zero => rw [zero_nsmul]; exact W.stored.supports_zero ..
    | succ _ ih => rw [succ_nsmul]; exact ih.add (W.stored.supports_aid ..)
  have a := entry_supported R ⊥ (fun i => n i • aid (W.F X)) (.of_forall fun _ => h _)
  rw [seed] at a
  exact a

theorem scalar_wl (n : I → ℕ) (X Y : M) :
    (V).A.wl X (scalar R n Y) = scalar R n (X ⊗ₒ Y) := by
  unfold scalar
  rw [entry_wl]
  refine congrArg _ (funext fun i => ?_)
  exact (map_nsmul (W.A.wlHom X Y Y) _ _).trans (congrArg _ (W.A.wl_aid X Y))

theorem scalar_gap {n : I → ℕ} (hn : Tendsto n U.f atTop)
    {X : M} (f : W.arr X X) :
    len _ X / 2 ≤ (len _).rk (@HSub.hSub ((V).arr X X) ((V).arr X X) ((V).arr X X) _ ((enlarge R).push.map f) (scalar R n X)) := by
  erw [entry_promotion, scalar, entry, entry, ← ULPlan.map_sub, ← h.len_eq X]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    ((U.ranked_transfers _).rk ..) (hn.eventually (event f))

variable {J : Type} {A : UFrame J}
  (s : Stock.Step A (fun _ => W) (fun _ => h))
  (t : Stock.Step A (fun _ => (enlarge R).V) (fun _ => (enlarge R).scale h))

local notation "ink" => Extension.ink A (fun _ => enlarge R)
local notation "P" => A.ranked (fun _ => M)
local notation "D" => A.ranked (fun _ => Stock.C (Extension.V (enlarge R)))

/-- Enlarged scalar after speed step (with criterion for newness below). -/
def outer (n : I → ℕ) (X : (P).cat) : t.stock.arr X X :=
  (D).map (t.stock.F X) (t.stock.F X) (fun j => scalar R n (X.rep j))

theorem outer_supported (n : I → ℕ) (X : (P).cat) :
    t.stock.stored.Supports ⊥ (outer R t n X) :=
  t.supports_map (fun _ => ⊥) X X _ (.of_forall fun _ => scalar_supported R n _)

theorem outer_wl (n : I → ℕ) (X Y : (P).cat) :
    t.stock.A.wl X (outer R t n Y) = outer R t n (X ⊗ₒ Y) :=
  (t.wl_map X Y Y _).trans ((D).map_congr _ _ (fun _ => scalar_wl R n _ _))

theorem outer_gap {n : I → ℕ} (hn : Tendsto n U.f atTop)
    (X : (P).cat) (f : s.stock.arr X X) :
    len _ X / 2 ≤ (len _).rk (@HSub.hSub (t.stock.arr X X) (t.stock.arr X X) (t.stock.arr X X) _ ((ink).map f) (outer R t n X)) := by
  obtain ⟨g, rfl⟩ := s.map_surjective (s.stock.F X) (s.stock.F X) f
  erw [Extension.ink_map, outer, ← (D).map_sub]
  exact le_of_tendsto_of_tendsto ((A.ranked_transfers _ X).div_const 2)
    ((A.ranked_transfers _).rk ..)
    (.of_forall fun j => scalar_gap R hn (X := X.rep j) (g j))

/-- The new arrow test on the tensor unit. -/
theorem new_arrow [U.CI] :
    ∃ g : t.stock.arr (tUnit _) (tUnit _), t.stock.stored.Supports ⊥ g ∧
      ∀ (X : (P).cat), 0 < len _ X →
      ∀ f : s.stock.arr (X ⊗ₒ tUnit _) (X ⊗ₒ tUnit _),
        (ink).map f ≠ t.stock.A.wl X g := by
  obtain ⟨n, hn⟩ := UFrame.CI.exists_tendsto U
  refine ⟨outer R t n _, outer_supported R t n _, fun X hX f e => ?_⟩
  have b := outer_gap R s t hn _ f
  rw [e, outer_wl, sub_self, Length.rk_zero, (len _).iso (tRUnit X)] at b
  exact (half_pos hX).not_ge b

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Diagonal
