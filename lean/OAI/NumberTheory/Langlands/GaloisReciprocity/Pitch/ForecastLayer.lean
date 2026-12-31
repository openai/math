module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Forecast
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Tally
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps

/-!
# Integration of weather inequalities
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open _root_.MeasureTheory Set

variable {R : ℝ}
abbrev belt (R : ℝ) := volume.restrict (Ioc (-R) R)

lemma Tally.mono_ae {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : Tally R f x) (hg : Tally R g y)
    (le : ∀ᵐ s ∂belt R, ∀ t, f s t ≤ g s t) : x ≤ y := by
  obtain ⟨a,ha,rfl,hf⟩ := hf
  obtain ⟨b,hb,rfl,hg⟩ := hg
  apply integral_mono_ae ha hb
  filter_upwards [le] with s hs
  rw [← (hf s).2, ← (hg s).2]
  exact integral_mono (hf s).1 (hg s).1 hs

lemma Tally.zero : Tally R (fun _ _ => 0) 0 :=
  ⟨_,integrable_zero _ _ _,integral_zero .., fun _ => ⟨integrable_zero ..,integral_zero ..⟩⟩

lemma Forecast.tally {w : Window} {T : Table} {t : ℝ → ℝ → Table}
    {C E} {c e : ℝ → ℝ → ℝ}
    (hc : Tally R c C) (he : Tally R e E)
    (ht : ∀ a i x, Tally R (fun s u => t s u a i x) (T a i x))
    (h : ∀ᵐ s ∂belt R, ∀ u, Forecast w (t s u) (c s u) (e s u)) :
    Forecast w T C E where
  floor a i _ hx :=
    Tally.zero.mono_ae (ht ..) (h.mono fun _ hs u => (hs u).floor a i hx)

  bound a i _ hx :=
    (ht ..).mono_ae (hc.scale _) (h.mono fun _ hs u => (hs u).bound a i hx)
  split ha i _ hx := le_antisymm
    ((ht ..).mono_ae ((ht ..).add (ht ..))
      (h.mono fun _ hs u => ((hs u).split ha i hx).le))
    (((ht ..).add (ht ..)).mono_ae (ht ..)
      (h.mono fun _ hs u => ((hs u).split ha i hx).ge))
  double a i _ hx :=
    ((ht ..).scale _).mono_ae ((ht ..).add he)
      (h.mono fun _ hs u => (hs u).double a i hx)
  rises ha := (ht ..).mono_ae ((ht ..).add he)
    (h.mono fun _ hs u => (hs u).rises ha)
  lip ha := (ht ..).mono_ae (((ht ..).add (hc.scale _)).add he)
    (h.mono fun _ hs u => (hs u).lip ha)
  step ha := ((ht ..).sub ((ht ..).scale _)).mono_ae
    (((ht ..).sub ((ht ..).scale _)).add he) (h.mono fun _ hs u => (hs u).step ha)

namespace Scene.Sound
variable {S : Static} {κ : Type} [Fintype κ] {X : Scene S κ} (h : X.Sound)
  {A} (d : κ → S.Flag A)
include h

theorem ge_draw (u) :
    (X.draw d).ge u = X.paint (fun i => (d i).ge u) := by
  apply Split.inj h
  intro i
  rw [← Beam.ge_flag, h.res_draw, Screen.ge_play, h.res_paint]

theorem gt_draw (u) :
    (X.draw d).gt u = X.paint (fun i => (d i).gt u) := by
  apply Split.inj h
  intro i
  rw [← Beam.gt_flag, h.res_draw, Screen.gt_play, h.res_paint]

end Scene.Sound

namespace Reading

open MeasureTheory.Langlands

variable {g : Geo} {A : Alphabet} {t : Reading g A}

def opp (h : t.Opposed) (τ : Ray g) : Biscore (g.S.Cut (A.prod t.B)) :=
  ⟨t.hot τ, t.cold τ, congrArg Score2.toScore (h τ)⟩

def paint (h : t.Opposed) (u : ℝ) : Paint g (A.prod t.B) where
  tag i τ := cond i ((t.cold τ).gt (-u)) ((t.hot τ).ge u)
  bot τ := (snapshot_good 0 (opp h τ) 0 u).pair_inf
  top τ := (snapshot_good 0 (opp h τ) 0 u).pair_sup

variable {b : Box} (a : Aperture g b) (y : g.F.board.Flag A) (i : ℤ)

theorem opposed_draw (h : t.Opposed) (ha : a.scene.Sound) :
    a.scene.draw (t.hot ∘ a.rays i) + a.scene.draw (t.cold ∘ a.rays i) = 0 := by
  rw [← ha.draw_add]
  exact (congrArg a.scene.draw (funext fun u => h (a.rays i u))).trans ha.draw_zero

variable {y}

/-- Price always nonnegative, without clipping. -/
theorem price_nonneg (h : t.Opposed) (ha : a.scene.Sound) :
    0 ≤ t.price y a i := by
  unfold price Stage.cost
  rw [← neg_add, neg_nonneg]
  let H := (a.stage y).base t.D
  let F := a.scene.draw (t.hot ∘ a.rays i)
  let G := a.scene.draw (t.cold ∘ a.rays i)
  change H.pair F + H.pair G ≤ _
  rw [Score.pair_comm H.toScore, Score.pair_comm H.toScore]
  refine (Score.pair_add_le F.l2 G.l2 H.l2).trans ?_
  rw [show F.toScore + G.toScore = 0 from
    congrArg Score2.toScore (opposed_draw a i h ha)]
  simp

theorem tally (h : t.Opposed) (ha : a.scene.Sound)
    (hy : (g.F.board.adjoin y t.D).InRange (-R) R)
    (hp : ∀ τ, (t.hot τ).InRange (-R) R) (hn : ∀ τ, (t.cold τ).InRange (-R) R) :
    Tally R (fun s u => ((paint h u).snap a i ((g.F.board.adjoin y t.D).ge s)).loss)
      (t.price y a i) := by
  let E : Biscore (a.scene.Cut (A.prod t.B)) :=
    ⟨a.scene.draw (t.hot ∘ a.rays i), a.scene.draw (t.cold ∘ a.rays i),
      congrArg Score2.toScore (opposed_draw a i h ha)⟩
  let P := (a.stage y).base t.D
  have ep : a.reduce.flag (g.F.board.adjoin y t.D) = P := a.reduce.flag_adjoin ..
  have bnd := ep ▸ a.reduce.flag_inRange hy
  have eq (s u) :
      (paint h u).snap a i ((g.F.board.adjoin y t.D).ge s) = snapshot P E s u := by
    unfold Paint.snap snapshot
    rw [← Beam.ge_flag, ep]
    congr 1
    funext t
    cases t <;> simp [E,ha.ge_draw,ha.gt_draw,paint,Function.comp_def]
  change Tally _ _ (-P.pair E.pos + -P.pair E.neg)
  rw [Score.pair_comm P.toScore, Score.pair_comm P.toScore, ← neg_add]
  simp_rw [eq]
  exact tally_price (E := E) bnd (ha.draw_inRange fun _ => hp _) (ha.draw_inRange fun _ => hn _)

private lemma finiteCharge {μ : Measure ℝ} {f : ℝ → EReal} {v : EReal}
    (h : Accrues μ f v) (hn : ∀ s, 0 ≤ f s) {x : ℝ} (hx : v ≤ x) :
    ∃ l : ℝ → ℝ, Integrable l μ ∧ (∫ s, l s ∂μ) ≤ x ∧
      ∀ᵐ s ∂μ, f s ≤ l s := by
  let q s := (f s).toENNReal
  have m : AEMeasurable q μ := h.lower.1.ereal_toENNReal
  have fin : (∫⁻ s, q s ∂μ) < ⊤ := by
    by_contra! inf
    have e := h.eq
    rw [eIntegral, top_unique inf, EReal.coe_ennreal_top,
      EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr h.lower.2.ne)] at e
    exact (EReal.coe_lt_top x).not_ge (e.le.trans hx)
  have hi := integrable_toReal_of_lintegral_ne_top m fin.ne
  have eq : ∀ᵐ s ∂μ, f s = ↑(q s).toReal := by
    filter_upwards [ae_lt_top' m fin.ne] with s hs
    rw [← EReal.toReal_coe_ennreal,
      EReal.coe_toReal (EReal.coe_ennreal_eq_top_iff.not.mpr hs.ne) (by simp)]
    exact (EReal.coe_toENNReal (hn s)).symm
  exact ⟨_,hi,EReal.coe_le_coe_iff.mp
    (((h.congr_ae eq).unique (Accrues.coe hi)).symm.trans_le hx),
    eq.mono fun _ => Eq.le⟩

def table (t : Reading g A) (y : g.F.board.Flag A) (k : Skyview g)
    (w : Window) : Table :=
  fun c j x => (x*c.len) * (t.weather y k w c).price c j x

lemma forecast {k : Skyview g} (hk : k.Sound) (f : k.Forecasts)
    (w : Window) (good : g.K.good w.p) (hr : 0 ≤ R)
    (h : t.Opposed) (hy : (g.F.board.adjoin y t.D).InRange (-R) R)
    (hp : ∀ τ, (t.hot τ).InRange (-R) R) (hn : ∀ τ, (t.cold τ).InRange (-R) R)
    {x : ℝ} (hx : (g.F.cost .low).toll R (g.F.board.adjoin y t.D) ≤ x) :
    ∃ E, E ≤ 16 * (2 * R * x) ∧ Forecast w (t.table y k w) ((2*R)*(2*R)) E := by
  obtain ⟨l,il,vl,hf⟩ := finiteCharge ((g.F.cost .low).toll_accrues hy)
    (fun _ => Fee.bill_nonneg ..) hx
  have one : Tally R (fun _ _ => 1) (2*R*(2*R)) := by
    have e := Tally.right (e := fun _ => 1) (show Integrable _ _ from integrable_const _) hr
    simpa [Real.volume_real_Ioc_of_le (neg_le_self hr), two_mul] using e
  refine ⟨_, ?_, Forecast.tally
    (t := fun s u => lossTable k w ((g.F.board.adjoin y t.D).ge s) (paint h u))
    one ((Tally.right il hr).scale 16) ?_ ?_⟩
  · gcongr
  · exact fun c j z => (tally _ j h (hk w good (pitchedBox w.p c j z)).sound hy hp hn).scale _
  · exact hf.mono fun _ hs u => f w good _ _ _ hs

end Reading
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
