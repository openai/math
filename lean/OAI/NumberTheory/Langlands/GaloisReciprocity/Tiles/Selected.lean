module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Cushion

/-!
# Selection in a frame session

Test square high (payoff), and preserve both root and all
sheet terminal pairings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Logic.Langlands.Pulse

section

variable {J : Type} {A : Alphabet} {L : Mill} {D : Drum A} {s : Side}
    {T : Texture L D s J} {r : Roster}

abbrev Palette.plan (P : Palette D s J) (c : P.colors) : Binding D s J P.panel :=
  ⟨P.recode c⟩

abbrev Draw.plan {P : Palette D s J} (d : Draw T r P) := P.plan d.color

abbrev Draw.image {P : Palette D s J} (d : Draw T r P) (j : J) (z : L.F.board.Flag A) :=
  (d.whereAt j).flag z

variable [Scope] [Clock] [Tick]

private def menu (C : Climate L.S) (T : Texture L D s J) (P : Palette D s J) :
    P.colors × Option J → Probe L.S (A.prod P.panel.rear)
  | (_,none) => ⟨[],(L.S.run (.left A P.panel.rear) (D.low C)).clip (-nib) nib⟩
  | (c,some j) =>
    let B := P.plan c
    let f := D.first C s P.panel.rear
    let g := B.second C
    ⟨[f.d.scale cap,f.e.scale cap,g.d.scale cap,g.e.scale cap],
      (B.sheet T C j).clip (-nib) nib⟩

end

variable [Scope] [Clock] {J : Type} [Fintype J] [Nonempty J]
    {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet} {D : ∀ [Tick], Drum A}
    {s : Side}

structure Draw.Selected (C : ∀ [Tick], Climate L.S)
    (T : ∀ [Tick], Texture L D s J)
    (r : ∀ [Tick], Roster)
    (z : ∀ [Tick], L.F.board.Flag A)
    (P : ∀ [Tick], Palette D s J)
    (d : ∀ [Tick], Draw T r P) : Prop where
  good : Often d.Good
  value : dot z z ≤ ink (d.value C z)
  root (j : J) :
    dot (d.image j z) ((d.slot j).play (D.low C)) = dot z (L.F.board.play (D.low C))
  sheet (j : J) :
    ink (d.plan.prize T (d.slot j) C cap (d.image j z) j) =
      ink (d.plan.prize T L.F.board C cap z j)

namespace Session

open Analysis.Langlands

variable
    {C : ∀ [Tick], Climate L.S}
    {T : ∀ [Tick], Texture L D s J}
    {r : ∀ [Tick], Roster}
    {z : ∀ [Tick], L.F.board.Flag A}
    {P : ∀ [Tick], Palette D s J} {ε : HR}
    (h : Session C T r z P ε)

include h


private lemma little :
    Negligible base ((glim fun [Tick] => (Nat.card (P.colors × Option J) : ℝ))^2 / rate) := by
  simp only [Nat.card_prod,Nat.cast_mul,glim_mul,mul_pow]
  rw [mul_comm _ ((glim _) ^ 2), mul_div_assoc]
  exact ((limited_std (Nat.card (Option J))).moderate.pow 2).mul_negligible h.small

variable [SessionKit]

section

variable (c : ∀ [Tick], P.colors)
  {X : ∀ [Tick], Screen L.S}
  (hx : Often (X.rank = 1)) {y : ∀ [Tick], X.Flag A} (ht : Tame y)
include hx ht

private lemma menu_root :
    ink ((menu C T P (c,none)).score (X.run (.left A P.panel.rear) y)) =
      dot y (X.play (D.low C)) := by
  let l : ∀ [Tick], Port A (A.prod P.panel.rear) := .left ..
  have p : Often (Placed C (L.S.run l (D.low C))) := by
    pulse [h.gauge.climate] with hc
    exact (placed_tag hc ..).run hc l
  have w := (SessionKit.clip h.gauge.climate p (h.gauge.rootAlong.tame.run l)).play hx
  have e := w.symm.gsubst_dot (ht.run l)
  rw [dot_comm,dot_comm _ (X.run l y)] at e
  refine e.trans ?_
  simp only [Screen.play_run,dot_run]

private lemma menu_prize (j : J) :
    ink ((menu C T P (c,some j)).score (X.run (.left A P.panel.rear) y)) =
      ink ((P.plan c).prize T X C cap y j) := by
  let l : ∀ [Tick], Port A (A.prod P.panel.rear) := .left ..
  have w := h.safe (P.plan c) j
  have m : Tame ((P.plan c).through X C cap (X.run l y)) := by
    rw [tame_iff]
    refine (tame_iff.mp (ht.run l)).of_le ?_ ?_
    · pulse; exact dist_nonneg
    pulse [h.gauge.climate] with hc
    exact (Turn.run_norm _ X ((P.plan c).good hc) cap _).trans
      (Turn.run_norm _ X (D.first_good hc ..) cap _)
  have e := ((SessionKit.clip h.gauge.climate w.1 w.2).play hx).symm.gsubst_dot m
  exact (dot_comm ..).trans (e.trans (dot_comm ..))

end

lemma select [SortInput] : ∃ d : ∀ [Tick], Draw T r P, Draw.Selected C T r z P d := by
  let l : ∀ [Tick], Port A (A.prod P.panel.rear) := .left ..
  have tests : Often (∀ a, (menu C T P a).test.InRange (-nib) nib) := by
    pulse
    rintro ⟨_,_|j⟩ <;> exact Score.inRange_clip _ (by linarith [nib_pos])
  obtain ⟨d,g,v,f⟩ := Texture.pick h.works h.ready h.steam h.cal l (menu C T P) tests h.little
  have ok (j : J) : Often ((d.slot j).rank = 1) := by pulse [g] with hg; exact hg.rank j
  have tm (j : J) : Tame (d.image j z) :=
    (SessionKit.reduce h.works (ok j)).tame h.steam.tame
  have cost (j : J) :
      Moderate base (dot (d.image j z) ((d.slot j).play (d.tag C j))) := by
    refine (tm j).mdot (Tame.play (ok j) (tame_bound h.gauge.drum.size ?_))
    pulse [h.gauge.climate] with hc
    unfold Draw.tag
    rw [(T.tag_meter hc j _).power,one_pow,one_mul]
    exact (T.power_bounds j).2
  have mv : Moderate base (ink (d.value C z)) := by
    unfold Draw.value
    rw [ink_sum]
    classical
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact moderate_zero
    | @insert j s hj ih => rw [Finset.sum_insert hj]; exact (cost j).add ih
  refine ⟨d,g,v,?_,?_⟩
  · intro j
    rw [← h.menu_root d.color (ok j) (tm j), ← h.menu_root d.color h.rank h.steam.tame]
    have e := f mv j (d.color,none)
    simp only [Beam.flag_run] at e
    exact e
  · intro j
    unfold Draw.plan
    rw [← h.menu_prize d.color (ok j) (tm j), ← h.menu_prize d.color h.rank h.steam.tame]
    have e := f mv j (d.color,some j)
    simp only [Beam.flag_run] at e
    exact e

end Session
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
