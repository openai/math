module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Verse
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Weighed
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Dyads

/-!
# Arithmetic to calibration

Using the dyad criterion (`Verse`):

* the arithmetically funded point meets the initial testing conditions,
* each window has the required mask choir from its mask price,
* cones grade with persistent bounds on fixed square-post readings.

Hence the weighing criterion for calibration.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open OpMat PageMatrix

variable {r : Run}

private def bankAxes (C : Canvas) : C.Out ⊕ C.Out ↪ C.I :=
  ⟨Sum.elim C.src C.dst, by rintro (_|_) (_|_) <;> simp [Canvas.src, Canvas.dst]⟩

private theorem bank_zone (C : Canvas) {R : Type} [Ring R] :
    zone (R := R) (bankAxes C) = zone C.src + zone C.dst := by
  ext i j
  rw [Matrix.add_apply]
  simp only [zone, Matrix.mul_apply, Fintype.sum_sum_type]
  rfl

private theorem card_ax (c : Challenge) :
    (Fintype.card c.C.Ax : ℝ) = (c.P.d : ℝ)^2 := by
  simp [Canvas.Ax, Axis, pow_two]

private theorem cash (c : Challenge) : c.cash = c.budget := by
  rw [Challenge.cash, Challenge.budget, card_ax, mul_comm]

namespace Run.Play

open ArithmeticGeometry.Langlands

variable {M : ℕ → Type} (F : r.Play M)

private def tag (i : ℕ) (m : M i) (j : r.C.Tags) : r.First i :=
  Word.mk _ (F.keys j i m)

private theorem hit (i m) : ∃ j, F.tag i m j = 1 := by
  obtain ⟨j, hj⟩ := F.pivot
  exact ⟨j, by simp [tag, hj]⟩

private theorem raw (i m) (x : r.Page i) :
    F.prelude i m x =
      r.c.raw (r.t i) (F.face i m) F.k (F.tag i m) x := by
  rw [prelude_apply, onset_apply, onset_apply, Challenge.raw, Challenge.rawBase]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ => ?_)
    (Finset.sum_congr rfl fun _ _ => ?_)) rfl
  · rw [factor, Kit.high_apply _ (r.c.cut_le ..)]
    rfl
  · rw [factor, Challenge.rawSecond]
    cases r.c.rank <;> simp
    exact Kit.t_apply _ (by decide) _ _ _

end Run.Play

namespace Bay

@[expose] public def frame (b : Bay r) : r.Frame b.Mark :=
  fun h i => b.γ i (h i)

namespace Story

variable {b : Bay r} {g : b.Story} {R : b.Radio}
    (v : g.Verse R)

local notation "sp" => b.primary

include v

private theorem dummy {d : Bool} {a : r.C.Ax → r.Tincture b.Mark d} (ha : Run.Solo a)
    (n) (f : r.Mime b.Mark) :
    ∃ read : b.Scan,
      (∀ i m, r.c.Fresh (r.t i) (read i m)) ∧
      ∀ w θ, r.Docked w θ →
        (g.triptych.stage w |>.book θ).cpos
          (inc (R := (g.triptych.stage w).R) (r.C.veil d n) *
              (g.triptych.stage w).post.motif a -
            inc (R := (g.triptych.stage w).R) r.C.tag *
              (g.triptych.stage w).post.noteCol f) =
          (R (sp w).width).pos θ read := by
  obtain ⟨k, hk⟩ := ha.dummy_grips n f
  obtain ⟨read, hr⟩ := hk.scan
  refine ⟨read, ?_, ?_⟩
  · intro i m x y he
    rw [hr, Run.dummy_apply, Run.dummy_apply, Run.masked_apply, Run.masked_apply]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun j _ => ?_)
      (Finset.sum_congr rfl fun j _ => ?_)
    · rw [he (.mask n (d,j)) (by simp [Challenge.bank])]
    · rw [he (.tag j) (by simp [Challenge.bank])]
  · intro w θ dock
    rw [← Postal.col_dummy]
    exact v.grip _ (b.resident_primary dock) hk read hr

section Funded

variable {x : g.triptych.first.S}
    (hx : Funded (R (b.primary .first).width) x)

include hx

private theorem prelude (θ) (dock : r.Docked .first θ) (F : r.Play b.Mark)
    (hj : ∀ i, (θ i).j = r.shift i F.k)
    (hlabel : ∀ i m, b.label i (θ i) m = F.face i m) :
    g.triptych.first.Begins θ x F := by
  obtain ⟨k, hk⟩ := F.pivot
  have hv := v.grip _ (b.resident_primary dock) (F.grip hk)
    (b.raw θ F.k F.tag F.hit) (by
      intro i m x y
      rw [Run.Play.raw, Run.Play.raw, ← hlabel]
      exact Iff.rfl)
  unfold Studio.Begins
  rw [hv]
  exact hx.raw _ _ hj _ _

variable {θ} (dock : r.Docked .first θ)
include dock

private theorem fresh_zone {J : Type} [Fintype J] (e : J ↪ r.C.I)
    (he : ∀ j, e j ∉ r.c.bank) :
    0 ≤ pairing x ((g.triptych.first.book θ).pos (zone e)) ∧
    0 ≤ pairing x ((g.triptych.first.book θ).neg (zone e)) := by
  have hs : Set.range e ⊆ r.c.bankᶜ := by rintro _ ⟨j, rfl⟩; exact he j
  obtain ⟨hp, hn⟩ := v.axes _ (b.resident_primary dock) e
  rw [hp, hn]
  exact ⟨hx.fresh _ dock.bound _ (fun _ _ => r.c.fresh_coords _ hs), hx.fresh_neg _ _ hs⟩

private theorem quiet : g.triptych.first.Quiet θ x where
  tag := (fresh_zone v hx dock _ (fun _ => by exact not_false)).2
  mask_pos _ _ := (fresh_zone v hx dock _ (fun _ => by exact not_false)).1
  mask_neg _ _ := (fresh_zone v hx dock _ (fun _ => by exact not_false)).2
  dummy h n f := by
    obtain ⟨read, hr, hv⟩ := dummy v h n f
    rw [hv _ _ dock]
    exact hx.fresh _ dock.bound read hr

private theorem fresh : g.triptych.first.Fresh θ x where
  energy := by rw [← cash]; exact hx.bound
  neg := by
    have hv := (v.axes _ (b.resident_primary dock) (bankAxes _)).2
    rw [← bank_zone, hv, ← cash]
    refine hx.bank_neg _ _ (r.c.bank_subset.trans ?_)
    rintro _ ⟨o, rfl⟩
    exact ⟨Sum.inl o, rfl⟩
  dst := (fresh_zone v hx dock _ (fun _ => by exact not_false)).1
  quiet := quiet v hx dock
  spare hr := by
    rw [box_box, ← zone_eq]
    exact (fresh_zone v hx dock _ (fun i => by
      change Canvas.I.src (true, i) ∉ r.c.bank
      simp [hr])).1

end Funded

private theorem awake (ha : Alert R) :
    ∃ x, g.triptych.first.Awake b.frame x := by
  have : ∃ x, Funded (R (sp .first).width) x := by
    rw [Bay.primary, Run.primary_first_width]
    exact ha.funds
  obtain ⟨x, hx⟩ := this
  exact ⟨x, fun _ d => fresh v hx d, fun _ _ _ _ _ =>
    prelude v hx _ (r.docked_port ..).first _ (fun _ => rfl) (fun _ _ => rfl)⟩

private theorem choir (ha : Alert R) (w θ) (dock : ∀ i, r.Docked w (θ i)) (d) :
    (g.triptych.stage w).Choir w θ (Run.call b.frame d) := by
  let a := Run.call b.frame d
  let c := fun k i m j => a k j i m
  have hc : ∀ k i m, r.c.Prim d (c k i m) k :=
    fun k i m j => b.near_basis _ _ _ _ _
  have hs (k) : Run.Solo (a k) := ⟨k, fun i m => (hc k i m).unit⟩
  have hr (k) := b.resident_primary (dock k)
  refine ⟨dock, hs, fun n z => ?_⟩
  rw [card_ax]
  refine le_trans (le_of_eq ?_) (ha.masks _ _ hr n d c hc z)
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨j, hj⟩ := (hs k).mask_grips n
  rw [← Postal.col_masked, ← v.grip _ (hr k) hj]
  · intro i m x y
    rw [Run.masked_apply, Run.masked_apply]
    exact Iff.rfl

section Fall

variable (sound : g.Sound) (rep : b.Repeats R)
    {p : Phase} {θ} (dock : r.Docked p.narrow θ)
    {x : (g.triptych.stage p.broad).S}

include sound rep dock

omit v in
private theorem radio_pos (q) :
    pairing x ((R (sp p.broad).width).pos θ q) ≤
      pairing (g.triptych.fall p x) ((R (sp p.narrow).width).pos θ q) :=
  sound.pairing_le _ _
    (rep.grades _ (b.resident_primary dock.broad) (b.resident_primary dock) q).1

omit v in
private theorem radio_neg (q) :
    pairing x ((R (sp p.broad).width).neg θ q) ≤
      pairing (g.triptych.fall p x) ((R (sp p.narrow).width).neg θ q) :=
  sound.pairing_le _ _
    (rep.grades _ (b.resident_primary dock.broad) (b.resident_primary dock) q).2

local notation "Q" => Studio.book (g.triptych.stage p.broad) θ
local notation "Z" => Studio.book (g.triptych.stage p.narrow) θ

private theorem fall_pos {J : Type} [Fintype J] (e : J ↪ r.C.I) :
    pairing x ((Q).pos (zone e)) ≤ pairing (g.triptych.fall p x) ((Z).pos (zone e)) := by
  rw [(v.axes _ (b.resident_primary dock.broad) _).1, (v.axes _ (b.resident_primary dock) _).1]
  exact radio_pos sound rep dock _

private theorem fall_neg {J : Type} [Fintype J] (e : J ↪ r.C.I) :
    pairing x ((Q).neg (zone e)) ≤ pairing (g.triptych.fall p x) ((Z).neg (zone e)) := by
  rw [(v.axes _ (b.resident_primary dock.broad) _).2, (v.axes _ (b.resident_primary dock) _).2]
  exact radio_neg sound rep dock _

private theorem fall_quiet (h : (g.triptych.stage p.broad).Quiet θ x) :
    (g.triptych.stage p.narrow).Quiet θ (g.triptych.fall p x) where
  tag := h.tag.trans (fall_neg v sound rep dock _)
  mask_pos _ _ := (h.mask_pos ..).trans (fall_pos v sound rep dock _)
  mask_neg _ _ := (h.mask_neg ..).trans (fall_neg v sound rep dock _)
  dummy ha n f := by
    obtain ⟨_, _, hv⟩ := dummy v ha n f
    refine (h.dummy ha n f).trans ?_
    rw [hv _ _ dock.broad, hv _ _ dock]
    exact radio_pos sound rep dock _

private theorem fall_calm (h : (g.triptych.stage p.broad).CalmAt θ x) :
    (g.triptych.stage p.narrow).CalmAt θ (g.triptych.fall p x) where
  charged :=
    { energy :=
        (pow_le_pow_left₀ dist_nonneg (sound.radius p x) 2).trans h.charged.energy
      neg := h.charged.neg.trans (fall_neg v sound rep dock _) }
  quiet := fall_quiet v sound rep dock h.quiet
  spare hr := by
    refine (h.spare hr).trans ?_
    rw [box_box, box_box, ← zone_eq, ← zone_eq]
    exact fall_pos v sound rep dock _

end Fall

omit v

private def prizeCut (r : Run) :
    LineCut r.kit r.C.side
      (((paneAxes r.P.first.coᶜ).trans (r.C.out false)).trans r.C.dst) :=
  ⟨r.b, fun _ _ => r.c.b_le _⟩

private theorem prizeCut_mat (w) :
    ((prizeCut r).dyad b.Mark).mat (g.post (sp w)) =
      box r.C.dst (g.post (sp w)).prize := by
  rw [LineCut.dyad_block _ _ false (fun _ => rfl), Postal.prize, ← pane_box,
    box_box, box_box]
  rfl

include v

private theorem prize (w) (θ) (dock : r.Docked w θ) :
    ((g.triptych.stage w).book θ).pos (box r.C.dst (g.triptych.stage w).post.prize) =
      (R (sp w).width).pos θ ((prizeCut r).dyad b.Mark).lit := by
  rw [← prizeCut_mat]
  exact (v.dyad _ (b.resident_primary dock) _ (by
    rw [prizeCut_mat]; exact (Postal.prize_idem _).map _)).1

private theorem fall_prize (sound : g.Sound) (rep : b.Repeats R)
    (p : Phase) {θ} (dock : r.Docked p.narrow θ) {x}
    (h : (g.triptych.stage p.broad).Won θ x (g.triptych.stage p.broad).post.prize) :
    (g.triptych.stage p.narrow).Won θ (g.triptych.fall p x)
      (g.triptych.stage p.narrow).post.prize := by
  refine le_trans h ?_
  rw [prize v _ _ dock.broad, prize v _ _ dock]
  exact radio_pos sound rep dock _

public theorem weighed (sound : g.Sound) (rep : b.Repeats R) (ha : Alert R) :
    g.triptych.Weighed b.frame where
  regular _ := sound.regular _
  truth _ := g.primary_truth _
  awake := awake v ha
  choir := choir v ha
  calm _ _ h θ d := fall_calm v sound rep d (h θ d.broad)
  prize d _ h := fall_prize v sound rep .finish d h

end Story

end Bay

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
