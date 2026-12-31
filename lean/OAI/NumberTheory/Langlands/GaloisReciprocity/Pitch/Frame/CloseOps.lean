module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Soft
public import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Proximity and size for flags
-/

@[expose] public section

noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame

open Analysis.Langlands

variable {I : Type} {U : UFrame I} {s : Frame U}

section
variable {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {x y z w : ∀ i, Score2 (L i)}

/-- Germ pairing. -/
def hp (_s : Frame U) (x y : ∀ i, Score2 (L i)) : U.H ℝ :=
  U.cls fun i => (x i).pair (y i)

omit [∀ i, CutOK (L i)] in
@[ultra_rule]
lemma hp_def (s : Frame U) (x y : ∀ i, Score2 (L i)) :
    s.hp x y = U.cls fun i => (x i).pair (y i) := rfl

lemma hp_comm (x y : ∀ i, Score2 (L i)) : s.hp x y = s.hp y x := by
  ultra with i
  rw [Score.pair_comm]

lemma Close.hp_left (h : s.Close x y) (gz : s.Sized z) :
    s.CostLE (s.hp x z) (s.hp y z) := by
  apply CostLE.of_bound (h.negligible.mul_moderate gz.moderate)
  ultra with i
  rw [← Score2.pairing_eq, ← Score2.pairing_eq]
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (abs_pairing_sub_le ..))

lemma Close.hp_right (h : s.Close x y) (gz : s.Sized z) :
    s.CostLE (s.hp z x) (s.hp z y) := by
  rw [hp_comm z x, hp_comm z y]
  exact h.hp_left gz

lemma Close.hp (h : s.Close x z) (g : s.Close y w) (hx : s.Sized x) (hy : s.Sized y) :
    s.CostLE (s.hp x y) (s.hp z w) :=
  (h.hp_left hy).trans (g.hp_right (hx.close h))

lemma Sized.hp (hx : s.Sized x) (hy : s.Sized y) : Moderate s.M (s.hp x y) := by
  apply (hx.moderate.mul hy.moderate).of_abs_le
  ultra with i
  rw [← Score2.pairing_eq]
  exact (abs_pairing_le ..).trans (le_abs_self _)

lemma Close.add (h : s.Close x z) (g : s.Close y w) :
    s.Close (fun i => x i + y i) (fun i => z i + w i) := by
  apply Close.of_le (h.negligible.add g.negligible)
  ultra with i
  simpa [Score2.coneAdd_eq] using dist_coneAdd_le (x i) (y i) (z i) (w i)

lemma Close.interp (h : s.Close x z) (g : s.Close y w)
    {t : I → ℝ} (ht : ∀ᶠ i in U.f, 0 ≤ t i ∧ t i ≤ 1) :
    s.Close (fun i => Langlands.interp (x i) (y i) (t i)) (fun i => Langlands.interp (z i) (w i) (t i)) := by
  apply Close.of_le (h.negligible.add g.negligible)
  ultra [ht] with i hi
  exact (dist_interp_interp_le _ _ _ _ hi.1 hi.2).trans
    (add_le_add (mul_le_of_le_one_left dist_nonneg (sub_le_self _ hi.1))
      (mul_le_of_le_one_left dist_nonneg hi.2))

lemma Sized.add (hx : s.Sized x) (hy : s.Sized y) : s.Sized (fun i => x i + y i) := by
  apply Sized.of_le (hx.moderate.add hy.moderate)
  ultra with i
  simpa [Score2.coneAdd_eq] using dist_coneAdd_le (x i) (y i) 0 0

end

variable {A B : I → Alphabet}

section

variable {R : I → Rack} {x y : ∀ i, (R i).Flag (A i)}

lemma Close.run (h : s.Close x y) (p : ∀ i, Port (A i) (B i)) :
    s.Close (fun i => (R i).run (p i) (x i)) (fun i => (R i).run (p i) (y i)) :=
  h.of_dist_le (Eventually.of_forall fun _ => (Rack.dist_run ..).le)

lemma Soft.run {r : I → ℝ} (h : s.Soft r x) (p : ∀ i, Port (A i) (B i)) :
    s.Soft r (fun i => (R i).run (p i) (x i)) := by
  obtain ⟨y, hy, h⟩ := h
  exact ⟨_, hy.mono (fun _ hi => Rack.run_inRange _ _ hi), (show s.Close x y from h).run p⟩

lemma Sized.run (h : s.Sized x) (p : ∀ i, Port (A i) (B i)) :
    s.Sized (fun i => (R i).run (p i) (x i)) := by
  apply Sized.of_le h.moderate
  ultra with i
  simpa using ((R i).dist_run (p i) (x i) 0).le

end

variable {S : I → Static} (X : ∀ i, Screen (S i))
  {D E : ∀ i, (S i).Flag (B i)}

lemma dist_play_le {S : Static} {B : Alphabet} (X : Screen S) (D E : S.Flag B) :
    dist (X.play D) (X.play E) ≤ dist D E := by
  rw [Screen.dist_play]
  exact mul_le_of_le_one_left dist_nonneg X.rank_le_one

lemma Close.play (h : s.Close D E) :
    s.Close (fun i => (X i).play (D i)) (fun i => (X i).play (E i)) :=
  h.of_dist_le (Eventually.of_forall fun _ => dist_play_le ..)

lemma Sized.play (h : s.Sized D) : s.Sized (fun i => (X i).play (D i)) := by
  apply Sized.of_le h.moderate
  ultra with i
  simpa using dist_play_le (X i) (D i) 0

variable {X} {x y : ∀ i, (X i).Flag (A i)}

lemma Close.adjoin (h : s.Close x y) (g : s.Close D E) :
    s.Close (fun i => (X i).adjoin (x i) (D i)) (fun i => (X i).adjoin (y i) (E i)) :=
  (h.run (fun _ => .left _ _)).add ((g.play X).run (fun _ => .right _ _))

lemma Sized.adjoin (h : s.Sized x) (g : s.Sized D) :
    s.Sized (fun i => (X i).adjoin (x i) (D i)) :=
  (h.run (fun _ => .left _ _)).add ((g.play X).run (fun _ => .right _ _))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame
