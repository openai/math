module

public import OAI.NumberTheory.Langlands.LatticeModifications.Observance.Glow
import OAI.CategoryTheory.Langlands.ReductionTail
import OAI.NumberTheory.Langlands.LatticeModifications.Prize
import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook
import OAI.Combinatorics.Langlands.GapSup

/-!
# Relay: verifying the Glow criterion

Relay conditional solver. The Picture estimates apply to one Dose snapshot;
we then work over epochs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Observance

open CategoryTheory.Langlands Combinatorics.Langlands
open Filter Supply KH Filigree Inspector
open scoped Ac _root_.Topology

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [Serre.Available.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {I ι : Type} [Fintype ι] {U : UFrame I} {y : ℕ → S.QuakeShape}


section Window
omit [Serre.Available] [VelocityKit]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {A : FB C}

/-- Debt outside the horizontal specialization controls debt of
the aperture film. Importantly, replacing the horizontal cut `y` by
`k` costs only at aperture `h`, not at viewport width `W`. -/
private lemma aperture_gap {h W : ℝ} (hp : 0 < h) (hw : h ≤ W)
    (x : Sb (win W A)) (y k : Sb (gen C A)) :
    gap (x ⊓ (tau h _).ker) ((up A hw).push (genRed h k)) ≤
      gap x (genRed W y) + h * gap y k := by
  have meet : genTail W h y = (genRed W y) ⊓ (tau h _).ker := by
    rw [genTail_of_le hw, ← genRed_up y hw, Mor.push_pull, (exact_up_tau A hw).range]
  rw [← genTail_of_le hw]
  refine (gap_triangle _ (genTail W h y) _).trans (add_le_add ?_ ?_)
  · rw [meet]
    exact (gap_inf₂ ..).trans (by rw [gap_self, add_zero])
  · rw [gap_eq, gap_eq, mul_sub]
    have mono : genTail W h y ⊔ genTail W h k ≤ genTail W h (y ⊔ k) :=
      sup_le (genTail_mono _ _ le_sup_left) (genTail_mono _ _ le_sup_right)
    refine (sub_le_sub (rk_mono mono) le_rfl).trans ?_
    rw [rk_genTail_of_le hw, rk_genTail_of_le hw, max_eq_left hp.le]

private lemma rk_expanded {h W : ℝ} (hp : 0 < h) (hw : h ≤ W) (k : Sb (gen C A)) :
    rk ((up A hw).push (genRed h k)) = h * rk k := by
  rw [← genTail_of_le hw, rk_genTail_of_le hw, max_eq_left hp.le]

end Window

section Picture

variable (x : Dose o l) (r : Viewport x.U)

omit [Serre.Available] in
private lemma scale_unit (one : ∀ i, r.width i = 1) (i : x.I) :
    (x.cap.sound r).scale i = x.unit i := by
  change r.width i * x.cap.unit i = _
  rw [one, one_mul]
  exact Terrain.prize_unit ..

omit [Fintype ι] in
private lemma shows_join (E : ι → CloudPic x r) (X : ι → ∀ i, Sb (x.cap.bus r i))
    (hX : ∀ j, (x.cap.sound r).Shows (X j) (E j)) (s : Finset ι) :
    (x.cap.sound r).Shows (fun i => s.sup fun j => X j i) (s.sup E) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact Sound.shows_bot _
  | @insert j s _ ih =>
    simp only [Finset.sup_insert]
    exact (hX j).sup ih

/-- Recover through raw representatives: an upper bound on picture
debt outside a possibly infinite occupant cut. -/
private lemma raw_debt (one : ∀ i, r.width i = 1) {E : CloudPic x r} {X : ∀ i, Sb (x.cap.bus r i)}
    (hX : (x.cap.sound r).Shows X E)
    (y : ∀ i, Sb (x.cap.bus r i))
    (δ : ℝ) (hd : 0 < δ)
    (debt : (elen _).eGap E.val ((x.cap.sound r).sub y) ≤ ENNReal.ofReal δ) :
    ∀ᶠ i in x.U.f, gap (X i) (y i) ≤ (2 * δ) * x.unit i := by
  rw [← hX.val] at debt
  have lim := (x.cap.sound r).tendsto_eGap X y
  have lt : ENNReal.ofReal δ < ENNReal.ofReal (2 * δ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  filter_upwards [lim.eventually (gt_mem_nhds (debt.trans_lt lt))] with i hi
  rw [← scale_unit x r one, ← div_le_iff₀ (Sound.scale_pos ..)]
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hi).le

private abbrev atWidth (k : Dispatch o S I) (h : ℝ) : Passage o S I h :=
  fun i s => genRed h (k i s)

private lemma estimate_gap
    (one : ∀ i, r.width i = 1)
    (E : ι → CloudPic x r) (y : x.Cuts) (k : Dispatch o S x.I)
    (h δ : ℝ) (hp : 0 < h) (hd : 0 < δ)
    (debt : ∀ s, (elen _).eGap (E s).val
      ((x.cap.sound r).sub (fun i => genRed (r.W i) (y i))) ≤ ENNReal.ofReal δ)
    (paid : ∀ᶠ i in x.U.f, gap (y i) (k i (x.word i)) ≤ δ * x.unit i)
    (V : CloudPic x r)
    (shows : (x.cap.sound r).Shows (expandAt x r h (atWidth k h)) V) :
    gap ((Finset.univ.sup E).film h) V ≤ (2 * (Fintype.card ι : ℝ) + h) * δ := by
  choose X hX using fun s => (x.cap.sound r).exists_shows (E s)
  have raw := eventually_all.mpr (fun s => raw_debt x r one (hX s) _ δ hd (debt s))
  have lim := ((shows_join x r E X hX Finset.univ).film h).gap shows
  apply le_of_tendsto lim
  filter_upwards [paid, raw, r.wide h] with i outside hdebt wide
  rw [div_le_iff₀ (Sound.scale_pos ..), scale_unit x r one]
  rw [one, one_mul] at wide
  change gap ((Finset.univ.sup fun s => X s i) ⊓ (tau (r.width i * h) _).ker) _ ≤ _
  erw [one, one_mul, expandAt, dite_eq_left wide]
  refine (aperture_gap hp wide _ (y i) _).trans ?_
  refine (add_le_add ((gap_sup_left ..).trans (Finset.sum_le_sum fun s _ => hdebt s))
    (mul_le_mul_of_nonneg_left outside hp.le)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

private lemma present (one : ∀ i, r.width i = 1)
    (k : Dispatch o S x.I) (h c : ℝ) (hp : 0 < h)
    (budget : ∀ᶠ i in x.U.f, rk (k i (x.word i)) ≤ c * x.unit i) :
    ∃ V : CloudPic x r,
      (x.cap.sound r).Shows (expandAt x r h (atWidth k h)) V ∧ rk V ≤ h * c := by
  have H : ∀ᶠ i in x.U.f, rk (expandAt x r h (atWidth k h) i) ≤
      (h * c) * (x.cap.sound r).scale i := by
    filter_upwards [budget, r.wide h] with i hi wide
    rw [one, one_mul] at wide
    erw [mul_assoc, scale_unit x r one, expandAt, dite_eq_left wide]
    exact (rk_expanded hp wide _).le.trans (mul_le_mul_of_nonneg_left hi hp.le)
  have v := (x.cap.sound r).shows_capture _ ⟨_, H⟩
  refine ⟨_, v, le_of_tendsto v.tendsto ?_⟩
  exact H.mono fun i hi => (div_le_iff₀ (Sound.scale_pos ..)).mpr hi

private abbrev toll (m h : ℝ) := h * m + 1 + 2 * (1 + (2 * m + h))

private lemma lock {m h c δ : ℝ} {J A V : CloudPic x r}
    (gross : rk V ≤ h * (c + m * δ))
    (full : |rk J - h * c| ≤ δ)
    (close : dist J A ≤ δ)
    (gapAV : gap A V ≤ (2 * m + h) * δ) :
    dist V J ≤ toll m h * δ := by
  have ju : gap J V ≤ δ + (2 * m + h) * δ :=
    (gap_triangle ..).trans (add_le_add ((gap_le_rdist ..).trans close) gapAV)
  have lo : h * c - δ ≤ rk J := by linarith [(abs_le.mp full).1]
  calc
    dist V J = (rk V - rk J) + 2 * gap J V := by
      change gap V J + gap J V = _
      rw [gap, gap, inf_comm]
      ring
    _ ≤ _ := by unfold toll; linarith

private lemma estimate
    (one : ∀ i, r.width i = 1)
    (E : ι → CloudPic x r) (y : x.Cuts) (k : Dispatch o S x.I)
    (h δ : ℝ) (hp : 0 < h) (hd : 0 < δ)
    (debt : ∀ s, (elen _).eGap (E s).val
      ((x.cap.sound r).sub (fun i => genRed (r.W i) (y i))) ≤ ENNReal.ofReal δ)
    (paid : ∀ᶠ i in x.U.f, gap (y i) (k i (x.word i)) ≤ δ * x.unit i)
    (c : ℝ)
    (budget : ∀ᶠ i in x.U.f, rk (k i (x.word i)) ≤ (c + Fintype.card ι * δ) * x.unit i)
    (J : CloudPic x r)
    (full : |rk J - h * c| ≤ δ) (close : dist J ((Finset.univ.sup E).film h) ≤ δ) :
    ∃ V : CloudPic x r, (x.cap.sound r).Shows (expandAt x r h (atWidth k h)) V ∧
      dist V J ≤ toll (Fintype.card ι) h * δ := by
  obtain ⟨V, showed, gross⟩ := present x r one k h _ hp budget
  exact ⟨V, showed, lock x r gross full close
    (estimate_gap x r one E y k h δ hp hd debt paid V showed)⟩

end Picture

section Uniqueness

omit [GenericKit] [Serre.Available] [VelocityKit] in
private lemma up_gap {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
    {A : FB C} {h W : ℝ} (hw : h ≤ W) (s t : Sb (win h A)) :
    gap ((up A hw).push s) ((up A hw).push t) = gap s t := by
  refine le_antisymm (Mor.gap_push ..) ?_
  exact ((up A hw).gap_pull _ _).trans' (by rw [
    (monic_up A hw).pull_push, (monic_up A hw).pull_push])

lemma converge_gap (x : Dose o l) (r : Viewport x.U)
    (one : ∀ i, r.width i = 1) {h : ℝ} {v v' : Passage o S x.I h} {V V' : CloudPic x r}
    (hv : (x.cap.sound r).Shows (expandAt x r h v) V)
    (hv' : (x.cap.sound r).Shows (expandAt x r h v') V') :
    Tendsto (fun i => gap (v i (x.word i)) (v' i (x.word i)) / x.unit i)
      x.U.f (𝓝 (gap V V')) := by
  refine (hv.gap hv').congr' ?_
  filter_upwards [r.wide h] with i hw
  rw [one, one_mul] at hw
  erw [scale_unit x r one, expandAt, expandAt, dite_eq_left hw, dite_eq_left hw]
  exact congrArg (· / _) (up_gap hw ..)

lemma converge_rdist (x : Dose o l) (r : Viewport x.U)
    (one : ∀ i, r.width i = 1) {h : ℝ} {v v' : Passage o S x.I h} {V V' : CloudPic x r}
    (hv : (x.cap.sound r).Shows (expandAt x r h v) V)
    (hv' : (x.cap.sound r).Shows (expandAt x r h v') V') :
    Tendsto (fun i => rdist (v i (x.word i)) (v' i (x.word i)) / x.unit i)
      x.U.f (𝓝 (dist V V')) := by
  change Tendsto _ _ (𝓝 (rdist V V'))
  simpa only [rdist, add_div] using
    (converge_gap x r one hv hv').add (converge_gap x r one hv' hv)

variable {d : Deck U} {t : Terrain l y}
  {f : Face} {j : ℕ} {b : ℚ} {w : I → Sigils}
  {P : ι → Province l} {u : ∀ s, Gallery (P s)} {h : ℝ}

private lemma same_target (x : Dose o l) {v v' : Passage o S x.I h}
    (ε : ℝ) (he : 0 < ε)
    (hv : Reflects j b P u x h v (ε / 3)) (hv' : Reflects j b P u x h v' (ε / 3)) :
    ∀ᶠ i in x.U.f, gap (v i (x.word i)) (v' i (x.word i)) / x.unit i < ε := by
  obtain ⟨⟨r, one⟩, _, hv⟩ := hv
  obtain ⟨-, _, hv'⟩ := hv'
  obtain ⟨J, V, jv, vV, close⟩ := hv r one
  obtain ⟨J', V', jv', vV', close'⟩ := hv' r one
  have : J = J' := tendsto_nhds_unique jv.2 jv'.2
  subst J'
  have closeVV : gap V V' < ε := calc
    _ ≤ dist V V' := gap_le_rdist ..
    _ ≤ _ := dist_triangle _ J _
    _ < ε := by rw [dist_comm J]; linarith
  exact (converge_gap x r one vV vV').eventually (gt_mem_nhds closeVV)

variable {v v' : Passage o S I h}

private lemma Glows.pin_gap (hv : Glows o d t f j b w P u h v)
    (hv' : Glows o d t f j b w P u h v') :
    Tendsto (fun i => gap (v i (w i)) (v' i (w i)) / t.unit B.gears (w i)) U.f (𝓝 0) := by
  have lo (i : I) := t.unit_pos B.gears (w i)
  refine tendsto_order.2 ⟨fun _ hneg => Eventually.of_forall fun i =>
    hneg.trans_le (div_nonneg (gap_nonneg ..) (lo i).le), ?_⟩
  intro ε he
  rcases hv.yaw.eq_or_lt with z|pos
  · filter_upwards [(hv.zero z.symm).eventually (gt_mem_nhds he)] with i hi
    refine (div_le_div_of_nonneg_right ?_ (lo i).le).trans_lt hi
    rw [gap]
    exact sub_le_self _ (rk_nonneg _)
  apply d.epoch.eventually_iff.mpr
  filter_upwards [hv.year.epic, hv.lit pos (ε / 3) (by positivity),
    hv'.lit pos (ε / 3) (by positivity)] with j has r s
  obtain ⟨A, z, ticket⟩ := has
  filter_upwards [ticket.eqn, same_target _ ε he (r A z ticket) (s A z ticket)]
    with i hi ok
  rw [hi]
  exact ok

private lemma Glows.pin (hv : Glows o d t f j b w P u h v) (hv' : Glows o d t f j b w P u h v') :
    Tendsto (fun i => rdist (v i (w i)) (v' i (w i)) / t.unit B.gears (w i)) U.f (𝓝 0) := by
  simpa only [rdist, add_div, add_zero] using (hv.pin_gap hv').add (hv'.pin_gap hv)

end Uniqueness

section

variable {α : Type*} {C : I → Type*} [∀ i, Lattice (C i)] [∀ i, OrderBot (C i)]
  [∀ i, Ranked (C i)]
omit [GenericKit] [Serre.Available] [VelocityKit]

private lemma gap_paid (q : I → ℝ) (pos : ∀ i, 0 < q i)
    (X k : α → ∀ i, C i)
    (h : ∀ s, Tendsto (fun i => gap (X s i) (k s i) / q i) U.f (𝓝 0))
    (t : Finset α) (y : ∀ i, C i) (hy : ∀ i, (t.sup fun s => k s i) ≤ y i) :
    Tendsto (fun i => gap (t.sup fun s => X s i) (y i) / q i) U.f (𝓝 0) := by
  have lim : Tendsto (fun i => ∑ s ∈ t, gap (X s i) (k s i) / q i) U.f (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum t (fun s _ => h s)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun i => div_nonneg (gap_nonneg ..) (pos i).le) fun i => ?_
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right ((gap_anti_right (hy i) _).trans (gap_sup ..)) (pos i).le

end

variable {D : Daylight S} {G : Legend.Patch l} {g : Rise l Unit} {d : Deck U}
  {t : Terrain l y} {f : Face} {j : ℕ} {b : ℚ} {w : I → Sigils}

-- A fixed finite earning set at one plaque.
private lemma earns
    (L : Clinic o D G)
    (year : OpenYear d f 1 0 w)
    {a : District g} (sound : a.Sound D G)
    {P : Province l} {u : Gallery P} (showing : a.Shows G u)
    (tests : ∃ K q, ∀ᶠ i in U.f, ∀ A z, Filigree.Ticket (d.epoch.inn i) f 1 0 w A z →
      Tested a K f j q b (stayDose (o := o) d t i A z))
    {k : Dispatch o S I} (hours : Hours (o := o) d t j b w a k)
    (n : ℕ+) (δ : ℝ) (hd : 0 < δ) :
    ∃ X : Dispatch o S I,
      Tendsto (fun i => gap (X i (w i)) (k i (w i)) / t.unit B.gears (w i)) U.f (𝓝 0) ∧
      (∀ᶠ i in U.f, ∀ A z, Filigree.Ticket (d.epoch.inn i) f 1 0 w A z →
        let x := stayDose (o := o) d t i A z
        ∀ v : x.Cuts, (∀ m, X m (x.word m) ≤ v m) →
          x.High a b δ (a.site u n) j v) := by
  obtain ⟨K, q, tested⟩ := tests
  obtain ⟨M, _, s, cut⟩ := sound.hasMint
  obtain ⟨C, qty⟩ := year.qty
  obtain ⟨R, low⟩ := L.lower sound cut showing K f j q b n C δ hd
  choose p wax paid using hours.earns s cut
  refine ⟨fun i e => R.sup fun m => p m i e, ?_, ?_⟩
  · exact gap_paid _ (fun i => t.unit_pos ..) (fun m i => p m i (w i))
      (fun _ i => k i (w i)) paid R _ (fun _ => Finset.sup_le (fun _ _ => le_rfl))
  · have allWax := eventually_all.mpr fun m : R => wax m.val
    filter_upwards [tested, qty, allWax] with i tested qty allWax
    intro A z ticket x v h
    refine low x (tested _ _ ticket) (qty ticket) v ?_
    intro m hm
    refine ⟨fun k => p m k (x.word k), ?_, .of_forall fun k => ?_⟩
    · intro N
      filter_upwards [ticket.eqn, allWax ⟨m, hm⟩ N] with k eq claim
      rw [Set.mem_ofPred, eq] at claim
      exact claim
    · exact le_trans (Finset.le_sup (f := fun m => p m k (x.word k)) hm) (h k)

private abbrev join (k : ι → Dispatch o S I) : Dispatch o S I :=
  fun i e => Finset.univ.sup fun s => k s i e

variable {a : ι → District g} {P : ι → Province l} {u : ∀ s, Gallery (P s)}
  {k : ι → Dispatch o S I}

private lemma earned (L : Clinic o D G) (tide : Tide o D G d t f j b w a P u)
    (hours : ∀ s, Hours (o := o) d t j b w (a s) (k s)) (n : ℕ+) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ i in U.f, ∀ A z, Filigree.Ticket (d.epoch.inn i) f 1 0 w A z →
      let x := stayDose (o := o) d t i A z
      ∃ v : x.Cuts,
        (∀ s, x.High (a s) b δ ((a s).site (u s) n) j v) ∧
        (∀ᶠ m in x.U.f, gap (v m) (join k m (x.word m)) ≤ δ * x.unit m) := by
  choose X paid high using fun s => earns L tide.year (tide.sound s) (tide.shows s)
    (tide.tested s) (hours s) n δ hd
  have small : ∀ᶠ i in U.f, gap (join X i (w i)) (join k i (w i)) ≤
      δ * t.unit B.gears (w i) := by
    have lim := gap_paid (fun i => t.unit B.gears (w i)) (fun i => t.unit_pos ..)
      (fun s i => X s i (w i)) (fun s i => k s i (w i))
      paid Finset.univ _ (fun i => le_rfl)
    exact (lim.eventually (gt_mem_nhds hd)).mono fun _ h =>
      ((div_lt_iff₀ (t.unit_pos ..)).mp h).le
  filter_upwards [d.epoch.eventually_iff.mp small, eventually_all.mpr high]
    with i small high
  intro A z ticket x
  refine ⟨fun m => join X m (x.word m), fun s =>
    high s A z ticket _ (fun m => Finset.le_sup (f := fun s => X s m (x.word m))
      (Finset.mem_univ _)), ?_⟩
  filter_upwards [ticket.eqn, small] with m e hi
  rw [Set.mem_ofPred, e] at hi
  exact hi

omit [Serre.Available] in
private lemma joins_cost
    (hours : ∀ s, Hours (o := o) d t j b w (a s) (k s))
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ i in U.f, ∀ A z, Filigree.Ticket (d.epoch.inn i) f 1 0 w A z →
      let x := stayDose (o := o) d t i A z
      ∀ᶠ m in x.U.f, rk (join k m (x.word m)) ≤
        ((∑ s, x.wage (a s) b x.t) + Fintype.card ι * δ) * x.unit m := by
  have annual := eventually_all.mpr fun s => (hours s).balanced δ hd
  filter_upwards [d.epoch.eventually_iff.mp annual] with i annual
  intro A z ticket x
  filter_upwards [ticket.eqn, annual] with m e hm
  rw [Set.mem_ofPred, e, Badges.forget_withZoom] at hm
  rw [Set.mem_ofPred]
  calc
    _ ≤ ∑ s, rk (k s m (x.word m)) := by
      simpa only [gap, inf_bot_eq, rk_bot, sub_zero] using
        gap_sup_left Finset.univ (fun s => k s m (x.word m)) ⊥
    _ ≤ ∑ s, (x.wage (a s) b x.t + δ) * x.unit m := Finset.sum_le_sum fun s _ => hm s
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]

private lemma glow (L : Clinic o D G) (tide : Tide o D G d t f j b w a P u)
    (hours : ∀ s, Hours (o := o) d t j b w (a s) (k s)) (h : ℝ) (hp : 0 < h) :
    Glows o d t f j b w P u h (atWidth (join k) h) := by
  refine ⟨tide.yaw.le, tide.year, fun z => (tide.yaw.ne' z).elim, ?_⟩
  intro _ ε he
  have tp : 0 < toll (Fintype.card ι) h := by unfold toll; positivity
  let δ := ε / toll (Fintype.card ι) h
  have hd : 0 < δ := div_pos he tp
  obtain ⟨n, spark⟩ := tide.spark h hp δ hd
  filter_upwards [earned L tide hours n δ hd, joins_cost (f := f) hours δ hd,
    tide.valid, spark, tide.ci] with i earns budget valid spark ci
  intro A z ticket
  let x := stayDose (o := o) d t i A z
  have H := valid A z ticket
  obtain ⟨v, high, paid⟩ := earns A z ticket
  have : x.U.CI := ci
  refine ⟨⟨Viewport.one x.U, fun _ => rfl⟩, H, ?_⟩
  intro r one
  obtain ⟨J, asc, full, close⟩ := spark A z ticket H r one
  obtain ⟨V, shows, near⟩ := estimate x r one
    (fun s => KH.displacement (P s) j H r ((b : ℝ) • (u s).fee n))
    v (join k) h δ hp hd (fun s => (high s).2 _ _ one) paid _
    (budget A z ticket) J full close
  exact ⟨J, V, asc, shows, near.trans (le_of_eq <| mul_div_cancel₀ _ tp.ne')⟩

variable (o l) in
theorem relay : Relay o l where
  pin := Glows.pin
  glow := glow

end OAI.NumberTheory.Langlands.LatticeModifications.Observance
