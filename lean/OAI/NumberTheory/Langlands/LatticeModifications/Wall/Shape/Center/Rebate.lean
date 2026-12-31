module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BallChordAPI.BallChord
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Sundial

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tail

/-! # Chord lower bound into the mosaic -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open Set

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {c : S.Center} {C : Scene S F} {t : Tag R.p F.K} {h : ∀ j, C.tag j = t}
  {κ : ℝ} {u : C.Strings → ℝ} (hu : c.Flicker C t h κ u)

include hu in
lemma Flicker.flat (B : Set C.Strings) (hB : ∀ z ∈ B, c.Paradigm C t h z) :
    C.FlatWS u B := by
  intro A _ _ _ _ _ _ hA x hx
  obtain ⟨b,hb,arc⟩ := hu.arc
  obtain ⟨v,hv,err⟩ := arc 0 ⟨le_rfl,hb.le⟩ hA x.path x.harbor fun z => hB _ (hx _)
  have eq : v = fun z => u (x.strings z) := funext fun z => by
    symm
    simpa [sub_eq_zero] using err z
  subst v
  exact hv

lemma paradigm_ball {x : C.Strings} (hx : x ∈ c.targets C t h) {s : ℝ} (hs : 0 < s) :
    ∀ z ∈ C.ball x s, c.Paradigm C t h z :=
  fun _ hz => ⟨s,hs,x,hx,Scene.Near.symm hz⟩

include hu

lemma Flicker.chord (api : Scene.BallChordAPI)
    {x : C.Strings} (hx : x ∈ c.targets C t h) {D y : ℝ}
    (full : ∀ z ∈ C.ball x D, y*D ≤ u z)
    {d : ℝ} (hd : d ∈ Ioc 0 D) {z} (hz : z ∈ C.ball x d) :
    y*d ≤ u z := by
  obtain ⟨pos, le⟩ := hd
  have uz := hu.nonneg z (paradigm_ball hx pos z hz)
  by_contra! hh
  have y0 : 0 < y := pos_of_mul_pos_left (uz.trans_lt hh) pos.le
  obtain ⟨e,he,ed⟩ := exists_between ((div_lt_iff₀' y0).mpr hh)
  have e0 := lt_of_le_of_lt (div_nonneg uz y0.le) he
  let a := d-e
  let r := e/D
  have a0 : 0 < a := sub_pos.mpr ed
  have aD : a < D := (sub_lt_self _ e0).trans_le le
  have D0 := a0.trans aD
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨div_nonneg e0.le D0.le,
    (div_le_one D0).mpr (ed.le.trans le)⟩
  have rd : r*D = e := div_mul_cancel₀ _ D0.ne'
  replace hz : z ∈ C.ball x ((1-r)*a+r*D) := by
    refine C.antitone_ball x ?_ hz
    rw [rd]
    calc
      _ ≤ 1*a+e := by gcongr; exact sub_le_self _ hr.1
      _ = d := by rw [one_mul, sub_add_cancel]
  obtain ⟨s,s0,sa⟩ := exists_between a0

  have bad := api.chord s0 sa aD (hu.flat _ (paradigm_ball hx s0))
    (fun w hw => hu.nonneg w (paradigm_ball hx a0 w hw)) full hr z hz
  rw [mul_zero,zero_add,mul_left_comm,rd] at bad
  exact he.not_ge ((le_div_iff₀' y0).mpr bad)

lemma Flicker.rebate (api : Scene.BallChordAPI)
    {D y : ℝ} (full : ∀ x ∈ c.tube C t h D, y*D ≤ u x) :
    ∀ d ∈ Ioc 0 D, ∀ x ∈ c.tube C t h d, y*d ≤ u x := by
  rintro d hd z ⟨x,hx,hz⟩
  exact hu.chord api hx (fun w hw => full w ⟨x,hx,Scene.Near.symm hw⟩) hd hz.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
