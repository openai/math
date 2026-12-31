module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene
public import OAI.NumberTheory.Langlands.FlagOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps

/-!
# Pane operations

transport by pane-varying ports (`route`), in particular gates (`act`),
and assembly of pane-varying static flags (`draw`).
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound

variable {S : Static} {ι : Type} [Fintype ι] {A B C : Alphabet} {X : Scene S ι}
  (h : X.Sound)
include h

theorem res_add (F G : X.Flag A) (i : ι) :
    (X.res i).flag (F + G) = (X.res i).flag F + (X.res i).flag G :=
  (h.exact i).flag_add F G

theorem paste_res (F : X.Flag A) : X.paste (fun i => (X.res i).flag F) = F :=
  h.flag_inj (h.res_paste _)

theorem draw_const (d : S.Flag A) : X.draw (fun _ => d) = X.play d := by
  apply h.flag_inj
  simp [h.res_draw]

theorem draw_zero : X.draw (fun _ => (0 : S.Flag A)) = 0 := by rw [h.draw_const, Screen.play_zero]

theorem draw_add (d e : ι → S.Flag A) :
    X.draw (fun i => d i + e i) = X.draw d + X.draw e := by
  apply h.flag_inj
  simp [h.res_draw, h.res_add]

theorem draw_scale (d : ι → S.Flag A) (t : ℝ) :
    X.draw (fun i => (d i).scale t) = (X.draw d).scale t := by
  apply h.flag_inj
  simp [h.res_draw]

theorem draw_inRange {d : ι → S.Flag A} {a b : ℝ} (hd : ∀ i, (d i).InRange a b) :
    (X.draw d).InRange a b := by
  apply (h.inRange_iff _ _ _).mpr
  intro i
  rw [h.res_draw]
  exact Screen.play_inRange _ (hd i)

theorem route_const (p : Port A B) (F : X.Flag A) : X.route (fun _ => p) F = X.run p F := by
  apply h.flag_inj
  simp [h.res_route]

section
variable (p : ι → Port A B)

theorem route_trans (q : ι → Port B C) (F : X.Flag A) :
    X.route (fun i => (p i).trans (q i)) F = X.route q (X.route p F) := by
  apply h.flag_inj
  simp [h.res_route, Rack.run_trans]

theorem route_zero : X.route p 0 = 0 := by
  apply h.flag_inj
  simp [h.res_route]

theorem route_add (F G : X.Flag A) : X.route p (F + G) = X.route p F + X.route p G := by
  apply h.flag_inj
  simp [h.res_route, h.res_add]

theorem route_scale (F : X.Flag A) (t : ℝ) :
    X.route p (F.scale t) = (X.route p F).scale t := by
  apply h.flag_inj
  simp [h.res_route]

theorem route_draw (d : ι → S.Flag A) :
    X.route p (X.draw d) = X.draw (fun i => S.run (p i) (d i)) := by
  apply h.flag_inj
  simp [h.res_route, h.res_draw, Screen.play_run]

theorem route_inRange {F : X.Flag A} {a b : ℝ} (hf : F.InRange a b) :
    (X.route p F).InRange a b := by
  apply (h.inRange_iff _ _ _).mpr
  intro i
  rw [h.res_route]
  exact Rack.run_inRange _ _ ((h.inRange_iff _ _ _).mp hf i)

end

theorem act_const (g : A.Gate B) (F : X.Flag A) : X.act (fun _ => g) F = X.run g.port F :=
  h.route_const g.port F

theorem act_refl (F : X.Flag A) : X.act (fun _ => .refl A) F = F := by
  simp [h.act_const]

section
variable (g : ι → A.Gate B)

theorem act_trans (k : ι → B.Gate C) (F : X.Flag A) :
    X.act (fun i => (g i).trans (k i)) F = X.act k (X.act g F) := by
  simp [act, Port.port_trans, h.route_trans]

theorem act_symm_act (F : X.Flag A) : X.act (fun i => (g i).symm) (X.act g F) = F := by
  apply h.flag_inj
  simp [h.res_act]

theorem act_act_symm (F : X.Flag B) : X.act g (X.act (fun i => (g i).symm) F) = F := by
  apply h.flag_inj
  simp [h.res_act]

theorem act_zero : X.act g 0 = 0 := h.route_zero _

theorem act_add (F G : X.Flag A) : X.act g (F + G) = X.act g F + X.act g G :=
  h.route_add _ F G

theorem act_scale (F : X.Flag A) (t : ℝ) : X.act g (F.scale t) = (X.act g F).scale t :=
  h.route_scale _ F t

theorem act_draw (d : ι → S.Flag A) :
    X.act g (X.draw d) = X.draw (fun i => S.run (g i).port (d i)) :=
  h.route_draw _ d

theorem act_inRange {F : X.Flag A} {a b : ℝ} (hf : F.InRange a b) :
    (X.act g F).InRange a b := h.route_inRange _ hf

end

theorem pair_route (p : ι → Port A B) (F G : X.Flag A) :
    (X.route p F).pair (X.route p G) = F.pair G := by
  rw [h.pair_eq, h.pair_eq F G]
  simp [h.res_route]

theorem pair_act (g : ι → A.Gate B) (F G : X.Flag A) :
    (X.act g F).pair (X.act g G) = F.pair G := h.pair_route _ _ _

theorem dist_route (p : ι → Port A B) (F G : X.Flag A) :
    dist (X.route p F) (X.route p G) = dist F G := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [h.dist_sq_eq, h.dist_sq_eq F G]
  simp [h.res_route]

theorem dist_act (g : ι → A.Gate B) (F G : X.Flag A) :
    dist (X.act g F) (X.act g G) = dist F G := h.dist_route _ _ _

theorem pair_draw (d e : ι → S.Flag A) :
    (X.draw d).pair (X.draw e) = ∑ i, X.wt i * ((X.pane i).rank * (d i).pair (e i)) := by
  rw [h.pair_eq]
  simp [h.res_draw]

theorem dist_le (F G : X.Flag A) {r : ℝ} (hr : 0 ≤ r)
    (hle : ∀ i, (X.pane i).rank = 1 → dist ((X.res i).flag F) ((X.res i).flag G) ≤ r) :
    dist F G ≤ r := by
  apply (sq_le_sq₀ dist_nonneg hr).mp
  refine le_trans ?_ (mul_le_of_le_one_left (sq_nonneg r) X.rank_le_one)
  rw [h.dist_sq_eq, h.rank_eq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (h.nonneg i)
  rcases (X.pane i).rank_spec with hi|hi
  · rw [(X.pane i).trivial_flag ((X.res i).flag F) hi,
       (X.pane i).trivial_flag ((X.res i).flag G) hi]
    simp [hi]
  · rw [hi, one_mul]
    exact (sq_le_sq₀ dist_nonneg hr).mpr (hle i hi)

theorem dist_draw_le (d e : ι → S.Flag A) {r : ℝ} (hr : 0 ≤ r)
    (hle : ∀ i, (X.pane i).rank = 1 → dist (d i) (e i) ≤ r) :
    dist (X.draw d) (X.draw e) ≤ r := by
  refine h.dist_le _ _ hr fun i hi => ?_
  simpa [h.res_draw, hi] using hle i hi

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound
