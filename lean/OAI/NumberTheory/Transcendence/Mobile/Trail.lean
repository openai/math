module

public import OAI.NumberTheory.Transcendence.Mobile.Endpoint
public import OAI.NumberTheory.Transcendence.Mobile.Costs

/-!
# Trails

If a machine has bounded instructions and we want to come close to a
down gate, we can perturb the instructions through several machines,
possibly changing gauges a few times, and end with a machine that
has an *exactly* down gate. `Trail` is the operational form of the
conclusion: there's a set of nearby instructions ending with a
down gate.

Other operations (mixers in the resampling procedure) are done at
the whole gate level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {m m' : e.Machine K} {a r p R t r' p' : ℝ} {G : Strategy e.setup}

/-- Precision cost for a gauge change. -/
def dye (e : Layout) (a : ℝ) :=
  2 * e.toll a 1 + 2 * e.bits

/-- Precision cost for the product. -/
def gas (e : Layout) (a : ℝ) :=
  e.recipe.length * (a + e.bits + 2)

lemma gas_nonneg (ha : 0 ≤ a) : 0 ≤ e.gas a := by
  have : 0 ≤ e.bits := Real.log_natCast_nonneg _
  unfold gas
  positivity

lemma near_full {ops : e.Inst → e.FullMat K}
    (hm : m.OpBound a) (ha : 0 ≤ a)
    (hn : ∀ i, Near r (-p) (m.op i) (ops i))
    (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    Near (e.recipe.length*r) (-p') m.full (e.recipe.map ops).prod := by
  have hp₀ : 0 ≤ p := le_trans (add_nonneg hpr (gas_nonneg ha)) hp
  refine (Near.list_prod hp₀ (fun i _ => (hn i).mono le_rfl (by linarith))
    (fun i _ => hm i)).mono le_rfl ?_
  change e.gas a - p ≤ _
  linarith

lemma Machine.Approx.full (h : Approx r p m m') (hm : m.OpBound a) (ha : 0 ≤ a)
    (hr : e.recipe.length*r ≤ r') (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    Near r' (-p') m.full m'.full :=
  (near_full hm ha h hpr hp).mono hr le_rfl

lemma near_undress {A B : e.FullMat K} {g h : e.Gauge K}
    (hn : Near r (-p) (twist g h A) B) (hg : g.Tame a) (hh : h.Tame a) (ha : 0 ≤ a)
    (hp : p' + e.dye a ≤ p) : Near r (-p') A (twist g⁻¹ h⁻¹ B) := by
  rw [← twist_cancel g h A]
  refine ((hn.mul_left (hg.inv.small ha)).mul_right (hh.inv.inv.small ha)).mono le_rfl ?_
  unfold dye bits volume at hp
  linarith

variable [CharZero K]

/-- Nearby instructions ending in a down gate. -/
def Trail (G : Strategy e.setup) (t R r p : ℝ) (m : e.Machine K) : Prop :=
  ∃ ops : e.Inst → e.FullMat K,
    (∀ i, Near r (-p) (m.op i) (ops i)) ∧ Down G t R (e.recipe.map ops).prod

lemma Down.trail_after (h : Down G t R m'.full) (hn : Machine.Approx r p m m') :
    Trail G t R r p m :=
  ⟨m'.op, hn, h⟩

namespace Trail

lemma mono (h : Trail G t R r p m) (hr : r ≤ r') (hp : p' ≤ p) :
    Trail G t R r' p' m :=
  let ⟨ops, hn, hd⟩ := h
  ⟨ops, fun i => (hn i).mono hr (neg_le_neg hp), hd⟩

lemma close (h : Trail G t R r p m) (hm : m.OpBound a) (ha : 0 ≤ a)
    (hr : r' + e.recipe.length*r ≤ R) (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    CloseDown G t r' p' m.full := by
  obtain ⟨ops,hn,hd⟩ := h
  exact hd.near (near_full hm ha hn hpr hp).symm hr

lemma approx (h : Trail G t R r p m') {d q} (hn : Machine.Approx d q m m')
    (hr : d + r ≤ r') (hp : p' + 1 ≤ p) (hq : p' + 1 ≤ q) :
    Trail G t R r' p' m := by
  obtain ⟨ops,h',hd⟩ := h
  refine ⟨ops, fun i => ((hn i).trans (h' i)).mono hr ?_, hd⟩
  rw [← max_add_add_right]; apply max_le <;> linarith

lemma wear (h : Trail G t R r p m') {g : e.Dress K} {d}
    (hg : ∀ v, (g v).Tame a) (ha : 0 ≤ a)
    (he : ∀ i, LowRank d (worn g m.op i - m'.op i))
    (hr : r + d ≤ r') (hp : p' + e.dye a ≤ p) :
    Trail G t R r' p' m := by
  obtain ⟨ops,hn,hd⟩ := h
  refine ⟨worn g⁻¹ ops, fun i => ?_, ?_⟩
  · have he' := (he i).neg
    rw [neg_sub] at he'
    exact near_undress (((hn i).symm.trans_lowRank he').symm.mono hr le_rfl) (hg _) (hg _) ha hp
  · rw [← walk_recipe.twist_prod]
    exact hd.wear _ _

lemma align (h : Trail G t R r p m') {g : e.Dress K}
    (he : worn g m.op = m'.op) (hg : ∀ v, (g v).Tame a) (ha : 0 ≤ a)
    (hp : p' + e.dye a ≤ p) :
    Trail G t R r p' m :=
  h.wear hg ha (fun _ => by rw [he, sub_self]; exact LowRank.zero) (add_zero _).le hp

end Trail

/-! ## Whole gate operations -/

lemma CloseDown.wear {A : e.FullMat K} (h : CloseDown G t r p A) {g g'}
    (hg : Gauge.Tame g a) (hg' : Gauge.Tame g' a) (ha : 0 ≤ a)
    (hp : p' + e.dye a ≤ p) : CloseDown G t r p' (twist g g' A) :=
  h.sides (slides_gauge _) (slides_gauge _) (hg.small ha) (hg'.inv.small ha)
    (by rw [add_assoc]; exact hp)

lemma CloseDown.rank {A B : e.FullMat K} (h : CloseDown G t r p A)
    {d} (he : LowRank d (A - B)) (hr : r' + d ≤ r) :
    CloseDown G t r' p B := by
  obtain ⟨C,hc,hs⟩ := h
  exact ⟨_, hc.add_rank he.neg hr, by rwa [show B - (C + -(A-B)) = A-C by abel]⟩

lemma CloseDown.push (h : CloseDown G t r p m.full) {g : e.Dress K} {d}
    (hg : ∀ v, (g v).Tame a) (ha : 0 ≤ a)
    (he : ∀ i, LowRank d (worn g m.op i - m'.op i))
    (hr : r' + e.recipe.length*d ≤ r) (hp : p' + e.dye a ≤ p) :
    CloseDown G t r' p' m'.full := by
  refine (h.wear (hg false) (hg false) ha hp).rank ?_ hr
  rw [twist_full]
  exact LowRank.list_prod_sub (fun i _ => he i)

lemma CloseDown.mix {A B : e.FullMat ℂ} (h : CloseDown G t r p A)
    {L R} (hl : MatSmall a L) (hr : MatSmall a R)
    (he : LowRows (mixer L * A * mixer R) B)
    (hp : p' + 2*a + 2*e.bits ≤ p) :
    CloseDown G t r p' B := by
  refine (h.sides ?_ ?_ (mixer_bound hl) (mixer_bound hr) hp).transfer he.formatted
  · exact slides_sector _
  · exact slides_sector _

lemma near_mask {A B : e.FullMat ℂ} (h : Near r a A B) (T) :
    Near r a (A * mask T) (B * mask T) := by
  obtain ⟨X,hx,he⟩ := h
  refine ⟨_, hx.mul_right (mask T), ?_⟩
  rw [← Matrix.sub_mul, ← Matrix.sub_mul]
  intro i j
  rw [mul_mask]
  split
  · exact he _ _
  · exact small_z

/-! ## Paths and locality helpers -/

variable {w : e.WorldData} {u : w.Param → ℂ}

lemma Paths.dial_small (f : Paths w) {M} (hm : MatSmall a M) (ha : 0 ≤ a) :
    (f.dial M).Small (a + 2*e.s) :=
  ⟨f.bound_speed M ha hm, (f.valid.P_bound false).mat.mono (by linarith [e.one_le_s])⟩

lemma small_ideal (hw : w.Valid) {T : GL e.B ℤ} (hT : GLBound e.s T) (v perm) :
    MatSmall (e.toll (5*e.s) 1) (w.ideal v T perm) := by
  have h := ((hw.P_bound (!v)).mul hT.complex).mul (hw.P_bound v).inv
  have h' : GLBound (5*e.s) (w.action v T) := h.mono (by linarith [e.log_cardB])
  exact small_routed perm (fun _ => small_register (by positivity) h'.mat)

lemma Paths.move_small (f : Paths w) (v i) :
    MatSmall (e.toll (5*e.s) 1) (f.move v i) := by
  cases v
  · exact small_ideal f.valid (f.bound_T _) _ _
  · exact small_ideal f.valid (f.bound_T _).inv _ _

/-- Specialized samples, keeping world fixed and moves variable. -/
structure Tray (e : Layout) where
  label : e.SampleIdx → e.B → e.Z
  η : e.Points

namespace Tray

variable (v : e.Tray)

def mkMachine (w : e.WorldData) (ctl : e.Control ℂ)
    (move : Bool → e.B → e.MoveMat ℂ) : e.Machine ℂ :=
  ⟨v.label, w.handle, w.r, v.η, move, ctl⟩

def actual (w : e.WorldData) (ctl : e.Control ℂ) (u : w.Param → ℂ) : e.Machine ℂ :=
  v.mkMachine w ctl (w.atPlace refHom u)

def localized (f : Net w R) (ctl : e.Control ℂ) : e.Machine ℂ :=
  v.mkMachine w ctl f.move

def ideal (f : Paths w) (M : Matrix e.B e.B ℂ) : e.Machine ℂ :=
  v.mkMachine w (f.dial M) f.move

lemma localized_local (f : Net w R) (ctl) :
    f.Local (v.localized f ctl) :=
  ⟨rfl,rfl,rfl⟩

lemma ideal_ideal (f : Paths w) (M) :
    f.Ideal M (v.ideal f M) :=
  ⟨rfl,rfl,rfl,rfl⟩

lemma approx_ideal {f : Paths w} (hf : f.Simulated u) (M) :
    Machine.Approx e.dust e.goodPrec (v.actual w (f.dial M) u) (v.ideal f M) :=
  Machine.approx_move rfl rfl rfl rfl rfl hf

lemma find_net (hw : w.Valid) (hr : (e.s : ℝ) ≤ R) (h : w.LocalAt u R p) :
    ∃ f : Net w R, ∀ (v : e.Tray) ctl,
      Machine.Approx e.dust p (v.actual w ctl u) (v.localized f ctl) := by
  obtain ⟨f,hf⟩ := exists_net hw hr h
  exact ⟨f, fun _ _ => Machine.approx_move rfl rfl rfl rfl rfl hf⟩

def nudge (P : GL e.B ℂ) (d : e.SampleIdx → e.B → ℤ) : e.Tray :=
  ⟨fun i => v.label i + reduce e.n (d i), fun i => v.η i - P • frac e.n (d i)⟩

lemma localized_nudge (f : Net w R) (ctl) {d}
    (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i)))
    (hr : (e.s : ℝ)^50 ≤ R) :
    ∃ g : e.Dress ℂ, (∀ i, (g i).Tame 0) ∧
      ∀ op, LowRank e.dust (worn g (v.localized f ctl).op op -
        ((v.nudge (w.P false) d).localized f ctl).op op) := by
  obtain ⟨g,hg,h⟩ := tiny_nudge (v.localized_local f ctl) hd
  refine ⟨g,hg,fun op => (h op).mono ?_⟩
  unfold dust Config.rankRatio
  gcongr

/-- Enter the zero-label regime; parameterize by coordinates X = M∙sum point. -/
def clean (P M : GL e.B ℂ) (X : e.Points) : e.Tray :=
  ⟨0, fun i => (P * M⁻¹) • X i⟩

lemma clean_slices (P M : GL e.B ℂ) (f : Net w R) (ctl) :
    Slices 2 (fun X => ((clean P M X).localized f ctl).full) :=
  Machine.slices (m := (clean P M 0).localized f ctl) (f := f) (P * M⁻¹).val ((clean P M 0).localized_local f ctl).step

/-- Lifts giving specified transformed sum points. -/
def Realizes (P : GL e.B ℂ) (M : Matrix e.B e.B ℂ) (X : e.Points) (a : ℝ) : Prop :=
  ∃ x : e.SampleIdx → e.B → ℤ, (∀ i, reduce e.n (x i) = v.label i) ∧
    (∀ i, VecSmall a (frac e.n (x i))) ∧
    ∀ i, M *ᵥ SumPoint P e.n (v.η i) (x i) = X i

lemma Realizes.mono {v : e.Tray} {P M X} (h : v.Realizes P M X a) {b} (ha : a ≤ b) :
    v.Realizes P M X b :=
  let ⟨x,h1,h2,h3⟩ := h
  ⟨x,h1,fun i => (h2 i).mono ha,h3⟩

lemma clean_realizes (P M : GL e.B ℂ) (X : e.Points) (a) :
    (clean P M X).Realizes P M.val X a := by
  refine ⟨fun _ => 0, fun i => reduce_zero _, fun i => ?_, fun i => ?_⟩
  · rw [frac_zero]; exact VecSmall.zero
  · simp [clean, ← gsmul, sumPoint_def, frac_zero, mul_smul]

lemma Realizes.clean {v : e.Tray} {P M : GL e.B ℂ} {X} (h : v.Realizes P M.val X a) :
    ∃ d, (∀ i, VecSmall a (frac e.n (d i))) ∧ v.nudge P d = Tray.clean P M X := by
  obtain ⟨x,hx,hb,he⟩ := h
  refine ⟨fun i => -x i, fun i => by rw [frac_neg]; exact (hb i).neg, ?_⟩
  unfold nudge Tray.clean
  congr 1
  · funext i
    rw [reduce_neg, hx, add_neg_cancel]
    rfl
  · funext i
    rw [frac_neg, ← he]
    simp [← gsmul, sumPoint_def, mul_smul, smul_add]

lemma Realizes.sends {v : e.Tray} {f : Paths w} {M X}
    (h : v.Realizes (w.P false) M X e.s) {T} (ht : e.keep ⊆ T) :
    ∃ pick : (e.Idle × e.SubSamples) ↪ e.Sector, ∀ i j,
      Reads (rectified (twist (Paths.output w) (Paths.encoder w)⁻¹
        ((v.ideal f M).full * mask T)))ᵀ
        PolyAction.Mon.val PolyAction.Mon.val PolyAction.Mon.val PolyAction.Mon.val
        (pick (i,j)) (X (e.front j)) := by
  obtain ⟨x,hx,hb,he⟩ := h
  let l : Lifts (v.ideal f M) e.s := ⟨x,hx,hb⟩
  refine ⟨((Function.Embedding.refl _).prodMap e.front).trans (f.pick l), fun i j => ?_⟩
  rw [← he]
  exact reads_rectified ((v.ideal_ideal f M).sends_mask l i (ht (e.front_kept j)))

end Tray
end OAI.NumberTheory.Transcendence.Mobile.Layout
