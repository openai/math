module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Beacon.Gloom
public import OAI.NumberTheory.Langlands.Yard
public import OAI.NumberTheory.Langlands.Search.LowerResults.LowerApi
import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Sites
import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Beacon.BeaconFlight
import OAI.NumberTheory.Langlands.Search.WindowFacts
import OAI.NumberTheory.Langlands.BandBasic
import OAI.NumberTheory.Langlands.Search.ScaleSmall

/-!
# Lower search placements

One axis at the anchor. Payload uses phase-balanced siting (independent
of scale). Spikes laid within each payload coordinate. Leftward price
limit is taken after scale.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Yard

open Restr Restr.Packet Fold Search Beacon Filter

variable {K P : GField} {r : Request K P}
  (y : Yard r)

private lemma eqA : y.b.A = Sites.A y.phase := by
  rw [y.A_eq,Sites.A,K.card_G]

variable {n : ℕ} (t : Sites.Lot n y.phase)

private def posn (i : Search.Lab 0 n 0) (x : ℝ) := t.center i + x*y.b.A

private def parcel (i : Search.Lab 0 n 0) (x z u : ℝ) :=
  y.cell (t.label i) (posn y t i x) (posn y t i z) u

private lemma eq_rect (i x z u) : parcel y t i x z u = t.rect y.V i x z u := by
  unfold parcel posn
  rw [y.eqA]
  rfl

private def G : Geo 0 n y.L where
  rect i x z u := y.s.ink.mark y.W (parcel y t i x z u)
  jet _ i := i.elim0
  opp _ i := i.elim0

variable [OrbitLaw]

private def Safe (n : ℕ) : Prop := 2 * Geo.xMax n * y.b.A ≤ y.phase.L

private lemma safe : ∀ᶠ i in dawn.U.f, Safe y (dawn.n i) := by
  filter_upwards [(N_atTop'.comp dawn.n_top).eventually
    (eventually_ge_atTop (2*y.b.A/y.phase.L))] with i hi
  have hp : 0 < (N (dawn.n i) : ℝ) := Nat.cast_pos.mpr (N_pos _)
  unfold Safe Geo.xMax
  field_simp
  exact (div_le_iff₀ y.L_pos).mp hi

variable {x x' z z' u u' : ℝ}

private lemma posn_mono (i) : Monotone (posn y t i) :=
  fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_right h y.A_pos.le)

private lemma parcel_mono (i) (hx : x' ≤ x) (hz : z ≤ z') (hu : u ≤ u') :
    parcel y t i x z u ≤ parcel y t i x' z' u' :=
  y.cell_mono _ (y.posn_mono t i hx) (y.posn_mono t i hz) hu

private lemma parcel_fit (hs : Safe y n) (i) (hr : Geo.RectOK n 1 x z u) :
    FitsPeak y.s y.W (parcel y t i x z u) := by
  apply y.fits_cell
  · unfold posn
    rw [add_sub_add_left_eq_sub, ← sub_mul]
    exact (mul_le_mul_of_nonneg_right (by linarith [hr.left,hr.right]) y.A_pos.le).trans hs
  · refine hr.top.trans (div_le_self zero_le_one ?_)
    exact one_le_pow₀ (by exact_mod_cast N_pos n)

private lemma valid (hs : Safe y n) : (G y t).Valid 1 where
  rect_mono i _ _ _ _ _ _ hr hr' hx hz hu := y.law.mark_mono _ (y.parcel_mono t i hx hz hu)
  rect_adjacent i {x m z u} hr hr' := by
    have h : Geo.RectOK n 1 x z u := ⟨hr.left,hr.le.trans hr'.le,hr'.right,hr.nonneg,hr.top⟩
    have hs' := (y.parcel_fit t hs i h).mono y.law (sup_le
      (y.parcel_mono t i le_rfl hr'.le le_rfl)
      (y.parcel_mono t i hr.le le_rfl le_rfl))
    refine hs'.apart y.law (Band.disjoint_profile (Band.disjoint_iff.mpr ?_) _ _)
    intro _ _ h₁ h₂
    exact (Band.mem_one.mp h₁).1.2.not_ge (Band.mem_one.mp h₂).1.1
  jet_mono _ i := i.elim0
  jet_one _ i := i.elim0
  opp_anti _ i := i.elim0
  opp_zero _ i := i.elim0
  jets_direct _ i := i.elim0
  box_rank i _ _ _ j lo hi hr _ _ := by
    simp only [Geo.box,G,iInf_of_empty,inf_top_eq,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
    rw [(y.parcel_fit t hs i hr).rk_mark y.law,
      parcel,y.cell_mass _ hr.nonneg (y.posn_mono t i hr.le)]
    unfold posn
    rw [add_sub_add_left_eq_sub, ← sub_mul]
    have := y.A_pos
    field_simp
  rects_direct x z u j hr hc hj he := by
    have ha := y.A_pos
    unfold Safe at hs
    rw [y.eqA] at ha hs
    simp only [G,y.eq_rect]
    refine FitsPeak.rank_direct y.law _ ?_ ?_
    · intro a
      rw [← y.mul_anchor]
      apply mul_le_mul_of_nonneg_right
      · exact t.peak ha hs y.L_pos y.vpos.le x z u j he hr hc _
      · exact y.law.star_L ▸ y.L_pos.le
    exact fun a b h => t.rect_disjoint ha hs (hj.ne h) (hr _) (hr _)

variable (p : Cfg 0 n)

private def start (ℓ : Labels 0 n) (s : Search.Win 0 n) :=
  y.posn t (ℓ 0) (p.δ * (offset 0 n s - 1))

private def F (ℓ s) := y.b.bump p (t.label (ℓ 0)) (start y t p ℓ s)

private lemma start_le (ℓ s) : start y t p ℓ s ≤ t.center (ℓ 0) :=
  add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos p.δ_pos.le (sub_nonpos.mpr (offset_lt_one s).le))
    y.A_pos.le)

private lemma conforms (h : y.b.Clear p) : (G y t).Fits p (F y t p) where
  inRange ℓ s := y.geometry.range h.spike _ _
  moment ℓ s := (spike y.geometry h _ _).sq
  level ℓ s {x z u} _ hr hx hz _ := by
    refine inf_le_left.trans ?_
    simp only [Finset.univ_eq_empty,Finset.sum_empty, sub_zero]
    change y.s.ink.mark y.W (y.parcel t _ x z u) ≤
      (y.s.ink.cue y.W (y.cell _ _ (_ + y.b.D p) _)).ge _
    rw [(y.fits h.spike _ _).ge y.law, sub_sub_cancel,
      y.cell_scale _ _ _ h.spike.u_pos.le, div_mul_cancel₀ _ h.spike.u_pos.ne']
    split
    · exact le_top
    apply y.law.mark_mono
    refine y.cell_mono _ (y.posn_mono t _ hx) ((y.posn_mono t _ hz).trans ?_) le_rfl
    exact le_of_eq (by unfold start posn Beacon.D; ring)

public theorem launch [LowerResults] {S : dawn.Ω → Type}
    [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)] [∀ w, CutOK (S w)]
    {H : ∀ w, Score y.L → Score (S w)} {h : ∀ w, S w → EReal}
    (ready : y.b.Ready H h y.W)
    (ext : ∀ w, ExtendsLift (dawn.cfg w).Λ (H w) (T 0 (dawn.n w.2) ^ 3)) :
    ∃ x, y.b.Launch H h x := by
  have lot (i : ℕ × ℕ) : ∃ t : Sites.Lot (dawn.n i) y.phase, ∀ a, t.center a ≤ -i.2 :=
    Sites.exists_left _ _ y.s.phase_valid y.law.star_e _
  choose t ht using lot
  let f : Listeners y.L := fun w => F y (t w.2) (dawn.cfg w)
  refine ready_launch ready (f := f) ?_ ?_
  · exact Eventually.of_forall fun w ℓ s =>
      ⟨_,_,(y.start_le _ _ _ _).trans (ht w.2 _),rfl⟩
  exact LowerResults.lower (L := fun _ => y.L) dawn H (fun i => G y (t i)) f
    (y.safe.mono fun i => y.valid (t i)) (Eventually.of_forall ready.lift)
    (Eventually.of_forall ext) (y.geometry.dawn_clear.mono fun w => y.conforms _ _)

end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Yard
