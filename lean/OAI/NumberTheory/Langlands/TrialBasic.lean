module

public import OAI.NumberTheory.Langlands.Trial
public import OAI.NumberTheory.Langlands.PPHom
public import OAI.NumberTheory.Langlands.PPTerm.Cost
public import OAI.NumberTheory.Langlands.PPLengthBasic
public import OAI.NumberTheory.Langlands.PP.Track
public import OAI.NumberTheory.Langlands.PPTerm.Term
import OAI.NumberTheory.Langlands.RawPP.Length.Mono.CostBound
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Homomorphisms preserve trial reads
-/

public section

namespace OAI.NumberTheory.Langlands.RawPP.Hom

universe u v w

variable {C : Ac.{u}} {P Q : RawPP C} (f : P.Hom Q)
variable {V : C → Type v} {I : Type w} {X : C}
variable {x : ∀ {Y}, V Y → P.pred Y} {y : ∀ {Y}, V Y → Q.pred Y}
variable {m : ∀ {Y}, I → P.pred Y} {n : ∀ {Y}, I → Q.pred Y}

theorem app_eval_of (t : PPTerm V X) (h : ∀ {Y} (i : V Y), f (x i) = y i) :
    f (t.eval x) = t.eval y := by
  induction t <;>
    simp only [PPTerm.eval, app_top, app_bot, app_sup, app_inf, app_map, app_pre, *]

theorem app_read_of (t : PPTrial V I X) (h : ∀ {Y} (i : V Y), f (x i) = y i)
    (k : ∀ {Y} (i : I), f (m i) = n (Y := Y) i) :
    f (t.read x m) = t.read y n := by
  apply f.app_eval_of
  rintro Y (i | i)
  · exact h i
  · exact k i

end OAI.NumberTheory.Langlands.RawPP.Hom

end

/-!
# Distance estimate for PP trial
-/

public section

namespace OAI.NumberTheory.Langlands

theorem RawPP.Length.Mono.abs_sub_le_dist {C : Ac} {P : PP C}
    {L : P.Length} (h : L.Mono) {X : C} (p q : P.pred X) :
    |L p - L q| ≤ L.dist p q :=
  abs_sub_le_iff.mpr ⟨(h.sub_le_gap ..).trans (h.gap_le_dist ..),
    (h.sub_le_gap ..).trans ((h.gap_le_dist ..).trans_eq (L.dist_comm ..))⟩

universe u w in
theorem RankPP.dist_read_le {C D : Ac} {V : C → Type u} {I : Type w} {X : C}
    (P : RankPP D) (G : AF C D) (t : PPTrial V I X)
    {p q : ∀ {Y}, V Y → P.pred (G Y)} {m n : ∀ {Y : C}, I → P.pred (G Y)}
    {b : ∀ {Y}, V Y → ℝ} {c : C → I → ℝ}
    (hp : ∀ ⦃Y⦄ (j : V Y), P.len.dist (p j) (q j) ≤ b j)
    (hm : ∀ Y j, P.len.dist (m (Y := Y) j) (n j) ≤ c Y j) :
    P.len.dist (t.read (S := P.toRawPP.pull G) p m)
        (t.read (S := P.toRawPP.pull G) q n) ≤
      t.cost (fun {Y} => Sum.elim b (c Y)) :=
  ((P.pull G).strict.mono.dist_eval t (Sum.elim p m) (Sum.elim q n)).trans
    (t.cost_mono (by
      rintro Y (j|j)
      · exact hp j
      · exact hm Y j))

end OAI.NumberTheory.Langlands

end

/-!
# Positive primitive comparisons with a track

When the lower endpoint is bottom, predicates in a track also make sense as
global predicates and executing in the track gives smaller output; when
the upper endpoint is top, it gives larger output.
-/

public section

namespace OAI.NumberTheory.Langlands.PP.Track

universe u v

variable {C D : Ac.{u}} {S : PP C} (t : S.Track)
variable (F : AF D C) {V : D → Type v} {X : D}
variable {x : ∀ {Y}, V Y → (S.toRawPP.pull F).pred Y}
variable {y : ∀ {Y}, V Y → (t.pp.toRawPP.pull F).pred Y}

theorem eval_le (h : t.lo = ⊥) (e : PPTerm V X)
    (hle : ∀ ⦃Y⦄ (i : V Y), (y i).val ≤ x i) :
    (e.eval y).val ≤ e.eval x := by
  induction e with
  | var i => exact hle i
  | bot => exact (congrArg (fun m => Mark.val m _) h).le
  | top => exact le_top
  | sup _ _ a b => exact sup_le_sup a b
  | inf _ _ a b => exact inf_le_inf a b
  | map f _ a =>
    exact sup_le (S.map_mono (F.map f) a) (by rw [h]; exact bot_le)
  | pre f _ a =>
    exact inf_le_of_left_le (S.pre_mono (F.map f) a)

theorem le_eval (h : t.hi = ⊤) (e : PPTerm V X)
    (hle : ∀ ⦃Y⦄ (i : V Y), x i ≤ (y i).val) :
    e.eval x ≤ (e.eval y).val := by
  induction e with
  | var i => exact hle i
  | bot => exact bot_le
  | top => exact (congrArg (fun m => Mark.val m _) h).ge
  | sup _ _ a b => exact sup_le_sup a b
  | inf _ _ a b => exact inf_le_inf a b
  | map f _ a =>
    exact le_sup_of_le_left (S.map_mono (F.map f) a)
  | pre f _ a =>
    exact le_inf (S.pre_mono (F.map f) a) (by rw [h]; exact le_top)

theorem grade_le (h : t.lo = ⊥) {X : C} (p : S.pred X) :
    (t.grade p).val ≤ p := by
  rw [val_grade, h, Mark.bot_apply, sup_bot_eq]
  exact inf_le_left

theorem le_grade (h : t.hi = ⊤) {X : C} (p : S.pred X) :
    p ≤ (t.grade p).val := by
  rw [val_grade, h, Mark.top_apply, inf_top_eq]
  exact le_sup_left

end OAI.NumberTheory.Langlands.PP.Track

end
