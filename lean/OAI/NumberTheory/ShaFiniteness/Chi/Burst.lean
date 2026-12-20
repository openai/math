module

public import OAI.NumberTheory.ShaFiniteness.Chi.Track
public import OAI.NumberTheory.ShaFiniteness.FS.RedSplit
public import OAI.NumberTheory.ShaFiniteness.FS.Charge
public import OAI.NumberTheory.ShaFiniteness.Ops.Moves

/-!
# One effective charge per burst
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace FS

open OAI.NumberTheory.RankCircuits Chi Tower

variable {D : Script} [TapeTheory] (S : FS D) (s : S.menu)
local notation "P" => S.slot s

section
variable (w : FinPlace D.K)

private lemma guard_full (σ) (m : Move D.K S.tape.Cut) (h : m.v ≠ D.here w σ) :
    (P).branch σ ⊤ ≤ S.guard S.view s m w := by
  classical
  let a := {τ | D.here w τ ≠ m.v}
  let R := ((P).pr a).map ⊤
  have r : (P).Split R := (P).split_top.map (D.rat_proj a)
  rw [Square.guard, ← Stage.Obj.Hom.map_top]
  refine le_sup_of_le_right ?_
  simpa only [R,(P).branch_pr, ite_eq_left (show σ ∈ a from h.symm)] using r σ

private lemma guard_here (σ) (m : Move D.K S.tape.Cut) (h : m.v = D.here w σ) :
    (P).branch σ (S.guard S.view s m w) = (P).branch σ (S.view s m.X) := by
  rw [Square.guard, (P).branch_sup, ← Stage.Obj.Hom.map_top, (P).branch_pr, ite_eq_right, sup_bot_eq]
  exact fun ht => ht h.symm

private lemma skips (σ) {A : S.tape.Hist} (h : A.At (· ≠ D.here w σ)) (B : S.tape.Hist)
    {K} (m : Matches ((P).flow w) ((P).bp w σ) (S.bases B s w) K) :
    Matches ((P).flow w) ((P).bp w σ) (S.bases (A ++ B) s w) K := by
  induction A with
  | nil => exact m
  | cons x A ih =>
    rw [List.cons_append, bases, Square.basesWith, Square.adjust_cons]
    split
    · refine (ih h.tail).skip (fun y => ?_) x.nonneg
      exact (P).red_mono w (guard_full S s w σ x h.head)
        ((P).bp_carries w σ ⊤ (by simp))
    · exact ih h.tail

end

lemma track {p} (hp : Unram D.K p) (w : FinEmb D.K p) (g : Levels)
    (f : VPlace D.K p → Fin g.n → S.tape.Cut)
    (split : ∀ v i, (P).Split (S.view s (f v i)))
    (X : Fin g.n → (P).obj.Cut) (split' : ∀ i, (P).Split (X i))
    (stable : ∀ i, (P).Stable (X i))
    (br : ∀ i σ, (P).branch σ (X i) =
      (P).branch σ (S.view s (f (VPlace.mk (D.emb w σ)) i))) :
    Track ((P).flow ⟨p,w⟩) g (fun j => S.bases (g.rush f j) s ⟨p,w⟩)
      (fun i => (P).red ⟨p,w⟩ (X i)) := by
  let u : FinPlace D.K := ⟨p,w⟩
  refine Chi.track ((P).bp u) ((P).sum_bp_apply u) (fun σ => ?_) (fun σ i m => ?_)
  · rw [g.rush_zero]
    have h : (P).SplitLat u ((P).base u) := by
      rw [← (P).enf_eq (u := u) hp]
      exact (S.full s).splitLat_enf _
    exact ⟨(P).hot_commute_power u (D.rat_proj _), h σ, h σ, fun _ => (P).shift_pos u⟩
  · let v := VPlace.mk (D.emb w σ)
    let z := g.step f v i
    obtain ⟨a,b,e,ha,hb⟩ := g.burst_split f i v
    rw [g.rush_succ, e, List.append_assoc, List.cons_append]
    apply skips S s u σ ha
    rw [bases, Square.basesWith, Square.adjust_cons, ite_eq_left (show u.1 = z.v.1 from rfl)]
    refine (skips S s u σ hb _ m).both (U := (P).red u (S.guard S.view s z u))
      ?_ ?_ ((P).stable_red u (stable i)) _
    · have h : (P).branch σ (S.guard S.view s z u) ≤ X i := by
        rw [guard_here S s u σ z rfl]
        exact (br i σ).ge.trans (split' i σ)
      exact fun _ hx => (P).red_mono u h ((P).bp_carries u σ _ hx)
    · have h : (P).branch σ (X i) ≤ S.guard S.view s z u := by
        rw [br, Square.guard]
        exact (split v i σ).trans le_sup_left
      exact fun _ hx => (P).red_mono u h ((P).bp_carries u σ _ hx)

end FS
end OAI.NumberTheory.ShaFiniteness
