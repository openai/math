module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Compass
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Ribbon.Digits
import OAI.NumberTheory.Langlands.FinLaw.Entropy

/-!
# Stitching the straightening codes

The triangular change of coordinates from the algebraic recoding lemma,
with its bounded-size error lists, yields a straightness certificate for
the p-digit panel. We use no rear letters here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open GaloisReciprocity Tiles Block Real

lemma entropy_list {A B T : Type} [Finite T] (P : FinLaw A)
    (f : A → B) (list : Set T) (g : T → B) (n : ℝ)
    (bound : list.ncard ≤ n)
    (h : ∀ x, ∃ a ∈ list, f x = g a) : P.entropy f ≤ log n := by
  choose a ha e using h
  let tag := fun x => (⟨a x,ha x⟩ : list)
  have : f = (fun a : list => g a) ∘ tag := funext e
  rw [this]
  refine (P.entropy_comp_le tag (fun a => g a)).trans ((P.entropy_le_log_card tag).trans ?_)
  have : Nonempty list := ⟨tag P.support_nonempty.choose⟩
  apply Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos)
  simpa using bound

namespace Input

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

def burden (X : Input p) : ℕ := (p ^ X.key.d) ^ X.q

open Ribbon

variable {X : Input p} {m : ℕ}

/-- Encode by a chosen recoding permutation. -/
def stick (e : Equiv.Perm (X.Axis → D p m)) :
    X.Dial m × (pane p m).rear ≃ (pane p m).cells X.Axis :=
  (((Equiv.prodPUnit _).trans (X.flat m)).trans e.symm).trans ribbon

lemma stitch {s : Side} {j : X.Axis} {T : Alphabet} [AddCommGroup T]
    (e : Equiv.Perm (X.Axis → D p m)) {t : Port T (X.Dial m)}
    (size : Nat.card T = (p^m) ^ Nat.card {i // Panel.needed s j i})
    {u : Equiv.Perm (X.Axis → D p m)} (tri : Recode.Triangular (p : D p m) u)
    (f : ({i // Panel.needed s j i} → D p m) → T)
    (h : (Set.range fun x => t.get ((X.flat m).symm (e x)) - f (fun i => u x i.1)).ncard
      ≤ X.burden) :
    (pane p m).Straight s j (stick e) t (log X.burden) := by
  classical
  refine ⟨blank, fun _ => .refl _, perm u, inferInstance, inferInstance,
    fun r => (f (ribbon.symm r),()), triangle tri, ?_,?_⟩
  · rw [card_blank,mul_one,size,card_pane,Nat.card_eq_fintype_card]
  · refine entropy_list _ _ _ (fun v => (v,())) _ (Nat.cast_le.mpr h) ?_
    rintro ⟨y,⟨⟩⟩
    obtain ⟨z,rfl⟩ := (X.flat m).symm.surjective y
    obtain ⟨x,rfl⟩ := e.surjective z
    refine ⟨_, ⟨x,rfl⟩, Prod.ext ?_ rfl⟩
    have key : stick e ((X.flat m).symm (e x),()) = ribbon x := by
      change ribbon (e.symm (X.flat m ((X.flat m).symm (e x)))) = _
      simp
    rw [key,perm_ribbon]
    simp only [Prod.fst_sub,ribbon_project]

lemma size_low (j : X.Axis) :
    Nat.card {i // Panel.needed .low j i} = X.key.n := by
  classical
  change Nat.card {i : Fin (X.key.n+1) // ¬ i = j} = _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  simp

lemma size_high (j : X.Axis) :
    Nat.card {i // Panel.needed .high j i} = 1 := by
  change Nat.card {i // i = j} = _
  simp

lemma van_flat (s : Side) (k) (j : X.Axis) (x : X.Axis → D p m) :
    (X.van (X.row m s k j)).get ((X.flat m).symm x) =
      Recode.shear (X.grid m s k j) x := by
  funext i
  change x i.succ - x 0 * X.grid m s k j i.succ = x i.succ - X.grid m s k j i.succ * x 0
  rw [mul_comm]

lemma cab_flat (s : Side) (k) (j : X.Axis) (x : X.Axis → D p m) :
    (X.cab (X.row m s k j)).get ((X.flat m).symm x) =
      (X.grid m s k).mulVec x j := by
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,X.grid_head,one_mul]
  rfl

theorem low_map (X : Input p) (m : ℕ) (c : X.Color) :
    ∃ E : X.Dial m × (pane p m).rear ≃ (pane p m).cells X.Axis,
      ∀ k, X.shade .low k = c → ∀ j, (pane p m).Straight .low j E
        (X.van (X.row m .low k j)) (log X.burden) := by
  obtain ⟨e,h⟩ := Recode.recode_low _ (X.grid_det m .low (X.matchmaker .low c))
  refine ⟨stick e, ?_⟩
  rintro k rfl j
  obtain ⟨u,t,a⟩ := h _ (X.match_dvd m .low k)
  obtain ⟨g,b⟩ := a j (X.grid_head ..)
  refine stitch e (by rw [size_low,card_tail]) t
    (fun y => g (fun i => y ⟨j.succAbove i, j.succAbove_ne i⟩)) ?_
  simp only [van_flat]
  rw [Fintype.card_fin] at b
  exact b

theorem high_map (X : Input p) (m : ℕ) (c : X.Color) :
    ∃ E : X.Dial m × (pane p m).rear ≃ (pane p m).cells X.Axis,
      ∀ k, X.shade .high k = c → ∀ j, (pane p m).Straight .high j E
        (X.cab (X.row m .high k j)) (log X.burden) := by
  obtain ⟨e,h⟩ := Recode.recode_high _ (X.grid_det m .high (X.matchmaker .high c))
  refine ⟨stick e, ?_⟩
  rintro k rfl j
  obtain ⟨u,t,a⟩ := h _ (X.match_dvd m .high k)
  refine stitch e (by rw [size_high,card_bit,pow_one]) t (fun y => y ⟨j,rfl⟩) ?_
  simp only [cab_flat]
  rw [Fintype.card_fin] at a
  exact a _

end Input
end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
