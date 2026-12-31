module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Sonde
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Audio
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Rules
public import OAI.NumberTheory.Langlands.Fall
import OAI.NumberTheory.Langlands.WeightMonodromy.DeskCost
import OAI.NumberTheory.Langlands.HodgeFlare

/-!
# Respond to analytic offers

Limit motions and grade tests answer analytic trials, giving the
Jensen comparison for our broad and central readings.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

namespace GradeSeq.Grades
variable {I : Type} {U : UFrame I} {w v : I → PosReal} {X : GradeSeq.{0,0} U}
variable {D : WidthDiv U w v} {x : (X.win w).Flags} {y : (X.win v).Flags}

public lemma pairing_fall [CutRepAPI] (h : X.Grades D x y) (z) :
    pairing z x ≤ pairing (X.fall D z) y :=
  (h.le_test z).trans (X.test_le_pairing_fall ..)
end GradeSeq.Grades

namespace WeightMonodromy.Hodge.Sonde
open Sight ArithmeticGeometry.Langlands.Adic EN _root_.Filter

variable {p : ℕ} [Fact p.Prime] {B : Blocks p} {t : Run} {J : ℕ} {i : Fin B.r} {Z : Type}

private lemma obtain_offers {T C : ℕ → Reply (AinfC p) B Z → Prop}
    (h : ∀ᶠ n in t.u.f, (trialRules p).can (t.s n) (T n) (C n)) :
    ∃ (d : ℕ → Drift p) (q : ∀ n, (d n).Trial) (o : ∀ n, Offer (d n) B Z),
      (∀ n, Still (q n)) ∧
      ∀ᶠ n in t.u.f,
        AllowedTrial (t.s n) (q n) ∧
        C n ((o n).atPoint (q n).c (q n).gc) ∧
        ∀ x : (q n).U, T n ((o n).atPoint x.val ((q n).gt x)) := by
  have ha (n) : ∃ (d : Drift p) (q : d.Trial) (o : Offer d B Z), Still q ∧
      ((trialRules p).can (t.s n) (T n) (C n) →
        AllowedTrial (t.s n) q ∧ C n (o.atPoint q.c q.gc) ∧
        ∀ x : q.U, T n (o.atPoint x.val (q.gt x))) := by
    by_cases hn : (trialRules p).can (t.s n) (T n) (C n)
    · obtain ⟨d,q,o,h1,h2,h3,h4,h5⟩ := hn
      exact ⟨d,q,o, ⟨h4,h3⟩, fun _ => ⟨⟨⟨h4,h3⟩,h1,h2⟩,h5⟩⟩
    · obtain ⟨_,d,q,o,_,_,h3,h4,_⟩ := h.exists
      exact ⟨d,q,o, ⟨h4,h3⟩, fun hp => (hn hp).elim⟩
  choose d q o hq hp using ha
  exact ⟨_,_,_,hq,h.mono hp⟩

variable [Env] (S : Sonde B t J i)

@[expose] public def grade : (S.C.active.win S.W).Flags → (S.C.active.win S.v).Flags :=
  S.C.active.fall S.K

variable {d : ℕ → Drift p}

private def choir (o : ∀ n, Offer (d n) B Z) : S.C.Choir Z d :=
  fun n m =>
    { q := fun x => (o n).y x (S.C.label n m)
      r := fun x => (o n).z x (S.C.label n m)
      q_ok := (o n).analyticY _
      r_ok := (o n).analyticZ _ }

variable [StationAPI] [PatchTheorem] [UltraResults] [SortTheorem] [CutRepAPI]

public lemma centerOK : S.center.desk.CenterOK (trialRules p) where
  tiny _ := S.center.paint_zero
    (fun n => by exact_mod_cast (t.s n).center_pos) S.center_bound
  short := S.center.paint_unit S.center_budget

private lemma col_near {ε : ℕ → ℝ} {a b : S.C.reel.Series (Matrix B.U Z (AinfC p))}
    (h : ∀ᶠ n in t.u.f, ∀ m, (trialRules p).Near (t.s n) (ε n) .terminal (a n m) (b n m)) :
    S.terminal.desk.col a = S.terminal.desk.col b := by
  ext j k
  simp only [Board.col, Matrix.of_apply]
  rw [← sub_eq_zero, ← map_sub]
  exact S.terminal.paint_zero (fun n => by exact_mod_cast (t.s n).terminal_pos p) S.terminal_bound _
    (h.mono fun _ hn m => hn m k j)

variable [Fintype Z]

private lemma flag_eq (F : S.C.Choir Z d) (z : Z ↪ B.Ax J) {u}
    (l : S.C.L) (x) (h : ((S.atWidth u).patch l).Full u) :
    F.flag z S.M.L (S.atWidth u) (S.M.rotate l) x =
      (S.atWidth u).desk.cap l z (F.y x) (F.zz x) := by
  rw [(S.atWidth u).desk_cap, GradeSeq.Patch.render_eq _ h]
  rfl

variable [ProbeAPI] [AudioAPI]

public lemma compare : JensenCompare (trialRules p) S.broad.desk S.center.desk S.grade := by
  intro Z _ z hz T C h a
  obtain ⟨d,q,o,hq,ho⟩ := obtain_offers h
  let F := S.choir o
  obtain ⟨x,hx⟩ := F.select_test S.terminal S.center hz S.long S.E S.K
    (S.M.pass q hq (ho.mono fun _ h => h.1)) (.of_forall S.jensen) a
  let l : S.C.L := fun n => (q n).gt (x n)
  let l' : S.C.L := fun n => (q n).gc
  rw [S.M.source_eq q hq, S.M.target_eq q hq,
    S.flag_eq F z l _ (S.terminal_full _), S.flag_eq F z l' _ (S.center_full _)] at hx
  let xt := fun n => (x n).val
  refine ⟨l, l', fun n => (o n).atPoint (xt n) (l n), fun n => (o n).atPoint (q n).c (l' n),
    ho.mono fun _ ho => ⟨ho.2.2 _, ho.2.1, rfl⟩, ?_⟩
  intro ε _ Q R h
  have hc : S.terminal.desk.cap l z (F.y xt) (F.zz xt) = S.terminal.desk.cap l z Q R := by
    rw [Board.cap, Board.cap, S.col_near (a := F.y xt) (b := Q) (ε := ε),
      S.col_near (a := F.zz xt) (b := R) (ε := ε)]
    · exact h.mono fun _ h m => (h m).2
    · exact h.mono fun _ h m => (h m).1
  have hg := S.broad.grades_cap z Q R hz S.terminal S.D l (S.broad_full l) (S.terminal_full l) rfl
  apply (hg.le_test a).trans
  rw [← hc]
  exact hx.trans (S.C.active.test_le_pairing_fall ..)

end WeightMonodromy.Hodge.Sonde
end OAI.NumberTheory.Langlands
