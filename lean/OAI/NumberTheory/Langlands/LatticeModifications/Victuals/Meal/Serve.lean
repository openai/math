module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal.Toast
public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal.Buffet

/-!
# Banquet service
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal

open _root_.CategoryTheory AG Space Wall
open Link
open Insertion Crewed Filter

section
variable {R : Roster} {S : Shape R} {O : Layer S} {f : Fan S}
    (w : f.Wrap) (h : (1 : ℕ∞) ≤ O.level)
    {J C I : Type} (D : Dialect J C S.Panel I)

local notation "Y" => w.yachtModel O h
local notation "X" => w.sailModel O h

variable (m : Bean (Walk (w.sailModel O h)) (Option S.Panel) I) (u : ℝ)

lemma peal_quote (pos : 0 < u) (dep : 0 < D.D)
    (z : Walk Y) (y : f.yachtOpen.space z.A.R)
    (eqn : (w.yachtView O h).app z.x = f.yachtOpen.ι.app y)
    (e : ∀ j, ((f.yachtEll j).pull f.yachtOpen.ι).Frame y)
    (nz : ∀ j, (e j).coeff ((w.jib.v j).eval y) ≠ 0) :
    peal w h D m u z =
      D.quote f u (fun j => z.A.val (z.A.ι ((e j).coeff ((w.jib.v j).eval y))))
        (marks m u (drops (w.hoist O h) z)) := by
  unfold peal Dialect.quote
  congr 1
  funext v
  cases v with
  | none => exact read_U w h D pos dep z y eqn
  | some j => exact read_V w h D z y eqn j (e j) (nz j)

variable [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C] [Nonempty C]
    [LinearOrder I] [Fintype I]
variable [Nonempty I] [Nonempty J]

lemma landing (law : m.Law) {P} (clean : D.Clean m P u)
    (z : Walk Y) (k : Knot J C D.d)
    (disc : 0 < (peal w h D m u z).discount D k) :
    (center w h z ∉ f.yachtU.zeroSet ∧
      ∀ j, center w h z ∈ (w.jib.V j).zeroSet) ∧
      ∃ n, m.F.dim n = 0 ∧ 0 < m.reach (drops (w.hoist O h) z) n := by
  have pos := clean.trial.money
  have dep : 0 < D.D := lt_of_lt_of_le (by norm_num) clean.depth
  let s := peal w h D m u z
  have reg : s.Regular := peal_regular w h D pos dep z
  have test := clean.test law (drops (w.hoist O h) z)
  have hit := Chime.Regular.hit (c := s) clean.toFit test k disc
  obtain ⟨eu, ev⟩ := reg.ring clean.toFit test hit
  obtain ⟨n, dim, hi, _⟩ := clean.ready law hit
  refine ⟨⟨(bell_U w h D pos dep z).mp eu, fun j => ?_⟩, n, dim, hi⟩
  by_contra hj
  have lo : -1 ≤ bell w h D u (some j) z - D.D := (ev j).1
  linarith only [clean.depth, lo, (bell_V w h D pos dep z j).mpr hj]

omit [LinearOrder I] [Fintype I] [Nonempty I] [Nonempty J] in
private lemma apex_eval {Z : Type*} (s : Z → Chime S.Panel I) (k : Knot J C D.d) (z) :
    apex (showpiece D s) k z = (s z).apex D k := by
  rw [apex, Finset.sum_apply]
  rfl

omit [LinearOrder I] [Fintype I] [Nonempty I] [Nonempty J] in
private lemma quote_eval
    (pos : 0 < u) (dep : 0 < D.D)
    (z : Walk Y) (k : Knot J C D.d)
    (y : f.yachtOpen.space z.A.R)
    (eqn : (w.yachtView O h).app z.x = f.yachtOpen.ι.app y)
    (e : ∀ j, ((f.yachtEll j).pull f.yachtOpen.ι).Frame y)
    (nz : ∀ j, (e j).coeff ((w.jib.v j).eval y) ≠ 0) :
    let F := showpiece D (peal w h D m u)
    let q := D.quote f u (fun j => z.A.val (z.A.ι ((e j).coeff ((w.jib.v j).eval y))))
      (marks m u (drops (w.hoist O h) z))
    cutPrice F D.κ k z = q.discount D k ∧ apex F k z = q.apex D k := by
  rw [← peal_quote w h D m u pos dep z y eqn e nz]
  exact ⟨rfl, apex_eval ..⟩

private lemma serve (law : m.Law) {P} (clean : D.Clean m P u)
    (p : S.Panel → ℝ) (i : Station Y)
    (hc : Buffet (till Y u) (showpiece D (peal w h D m u))
      (lift Y u (D.gross w h p)) D.σ D.κ i D.d) :
    ∃ b : Banquet w h D, b.Ready p m u := by
  have pos := clean.trial.money
  have dep : 0 < D.D := lt_of_lt_of_le (by norm_num) clean.depth
  let b : Banquet w h D :=
    ⟨i.X, i.down, ticket (till Y u) (showpiece D (peal w h D m u))
      (lift Y u (D.gross w h p)) D.σ D.κ i⟩
  have disc (k) (a : Walk b.X) (ha : 0 < a.eval (b.ticket k).D) :
      0 < (peal w h D m u (drops i.down a)).discount D k :=
    pos_of_mul_pos_right (ha.trans_eq (hc.discount k a)) pos.le
  refine ⟨b, i.noble, hc.eff, hc.cash, hc.weak, ?_, hc.pay, ?_, ?_, ?_⟩
  · exact ticket_bill (till Y u) (showpiece D (peal w h D m u))
      (lift Y u (D.gross w h p)) D.σ D.κ i
  · exact fun k a ha => (landing w h D m u law clean _ k (disc k a ha)).1
  · exact fun k a ha => (landing w h D m u law clean _ k (disc k a ha)).2
  · intro k a y eqn e nz
    obtain ⟨c, t⟩ := quote_eval w h D m u pos dep (drops i.down a) k y eqn e nz
    exact ⟨(hc.discount k a).trans (congrArg (u * ·) c),
      (hc.apex k a).trans (congrArg (u * ·) t)⟩

end

variable {R : Roster} {S : Shape R}
variable [StampAPI] [LiftAPI R.toGround] [PrincipalizeLaw S] [SeasonAPI S]

theorem banquetLaw : BanquetLaw S where
  cook w h _ yacht D _ _ p eqn m _ _ work _ u clean := by
    have event := buffet (toasted w h D yacht work eqn clean)
      (good yacht clean.trial.money clean.rat)
      (fun z => (clean.test work.toLaw (drops (w.hoist _ h) z)).regular _)
      clean.unit clean.enough clean.κ.le clean.cash.κ
    have bot := neBot yacht
    obtain ⟨i, hc⟩ := Filter.Eventually.exists (f := often _) event
    exact serve w h D _ _ work.toLaw clean p i hc

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal
