module

public import OAI.Analysis.RealGerm
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Metric

/-!
# Components

From ultraproduct-valued volumes to real-valued volumes, metric, and
completeness via a weak diagonal closure property.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

open MeasureTheory Set Filter Topology

/-- Group of heights. On admissible heights we have a real standard-part property. -/
class HeightGroup (H : Type*) [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] where
  liftH : ℝ →+o H
  strictMono_liftH : StrictMono liftH
  legal : AddSubgroup H
  range_between {r s : ℝ} {t : H} : t ∈ legal → liftH r ≤ t → t ≤ liftH s → ∃ a, liftH a = t

export HeightGroup (liftH strictMono_liftH)

variable {H : Type*} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
  [HeightGroup H]

@[simp] theorem liftH_le {a b : ℝ} : (liftH a : H) ≤ liftH b ↔ a ≤ b :=
  strictMono_liftH.le_iff_le

@[simp] theorem liftH_inj {a b : ℝ} : (liftH a : H) = liftH b ↔ a = b :=
  strictMono_liftH.injective.eq_iff

def realH (h : H) : ℝ := Function.invFun liftH h

@[simp] theorem realH_liftH (a : ℝ) : realH (liftH a : H) = a :=
  Function.leftInverse_invFun strictMono_liftH.injective a

theorem liftH_realH {r s : ℝ} {t : H} (ht : t ∈ HeightGroup.legal)
    (l : liftH r ≤ t) (u : t ≤ liftH s) :
    liftH (realH t) = t := by
  obtain ⟨a, rfl⟩ := HeightGroup.range_between ht l u
  rw [realH_liftH]

variable {X : Type*} [Lattice X] [Ledger X H]

/-- Square integrability condition in one direction. -/
def Thin (x y : X) : Prop :=
  ∃ f : ℝ → ℝ, IntegrableOn f (Ioi 0) ∧ ∀ s : ℝ, 0 ≤ s → call x y s ≤ liftH (f s)

/-- In the same metric component. -/
def Same (x y : X) : Prop := Thin x y ∧ Thin y x

/-- Basepoint and unit normalisation for the component construction. -/
class IsOrigin (o : X) : Prop where
  vol_mem (x : X) : vol x ∈ HeightGroup.legal
  vol_origin : vol o = 0
  vol_shift_origin (s : ℝ) : vol (shift o s) = liftH s

@[ext] structure Component (o : X) where
  val : X
  same : Same o val

/-- Realisation of countably many constraints on gaps. -/
def Closeable (p : X → Prop) : Prop :=
  ∀ (x : ℕ → X) (r : ℕ → ℝ),
    (∀ n, ∃ y, p y ∧ ∀ i ≤ n, gap (x i) y ≤ liftH (r i) ∧ gap y (x i) ≤ liftH (r i)) →
    ∃ y, p y ∧ ∀ i, gap (x i) y ≤ liftH (r i) ∧ gap y (x i) ≤ liftH (r i)

variable {x y z w o : X} {s r : ℝ}

theorem Thin.of_le (h : y ≤ x) : Thin x y := by
  refine ⟨fun _ => 0, integrableOn_zero, fun s hs => ?_⟩
  rw [call_of_le h hs, map_zero]

theorem Thin.trans (h : Thin x y) (h' : Thin y z) : Thin x z := by
  obtain ⟨f, hf, bf⟩ := h
  obtain ⟨g, hg, bg⟩ := h'
  refine ⟨fun s => f (1/2*s) + g (1/2*s), ?_, ?_⟩
  · have sc (f : ℝ → ℝ) (h : IntegrableOn f (Ioi 0)) :
        IntegrableOn (fun s => f (1/2*s)) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff f 0 (by norm_num)).mpr (by rwa [mul_zero])
    exact (sc f hf).add (sc g hg)
  · intro s hs
    have h := call_triangle x y z (1/2*s) (1/2*s)
    rw [show 1/2*s + 1/2*s = s by ring] at h
    rw [map_add]
    exact h.trans (add_le_add (bf _ (by positivity)) (bg _ (by positivity)))

theorem Thin.sup (h : Thin x y) (h' : Thin z w) : Thin (x ⊔ z) (y ⊔ w) := by
  obtain ⟨f, hf, bf⟩ := h
  obtain ⟨g, hg, bg⟩ := h'
  refine ⟨fun s => f s + g s, hf.add hg, fun s hs => ?_⟩
  rw [map_add]
  exact (call_sup_le ..).trans (add_le_add (bf _ hs) (bg _ hs))

theorem Thin.inf (h : Thin x y) (h' : Thin z w) : Thin (x ⊓ z) (y ⊓ w) := by
  obtain ⟨f, hf, bf⟩ := h
  obtain ⟨g, hg, bg⟩ := h'
  refine ⟨fun s => f s + g s, hf.add hg, fun s hs => ?_⟩
  rw [map_add]
  exact (call_inf_le ..).trans (add_le_add (bf _ hs) (bg _ hs))

theorem Thin.gap_bounded (h : Thin x y) : ∃ s, gap y x ≤ liftH s := by
  obtain ⟨_, _, b⟩ := h
  exact ⟨_, (call_zero x y) ▸ b _ le_rfl⟩

theorem Same.refl (x : X) : Same x x := ⟨Thin.of_le le_rfl, Thin.of_le le_rfl⟩

theorem Same.symm (h : Same x y) : Same y x := ⟨h.2, h.1⟩

theorem Same.trans (h : Same x y) (h' : Same y z) : Same x z :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem Same.sup (h : Same x y) (h' : Same z w) : Same (x ⊔ z) (y ⊔ w) :=
  ⟨h.1.sup h'.1, h.2.sup h'.2⟩

theorem Same.inf (h : Same x y) (h' : Same z w) : Same (x ⊓ z) (y ⊓ w) :=
  ⟨h.1.inf h'.1, h.2.inf h'.2⟩

section origin

variable (o) [IsOrigin o]
include o

theorem vol_shift_of_origin (x : X) (s : ℝ) : vol (shift x s) = vol x + liftH s := by
  have h := vol_shift_sub x o s
  rw [IsOrigin.vol_shift_origin (o := o), IsOrigin.vol_origin (o := o), sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

theorem thin_of_shift (h : y ≤ shift x s) : Thin x y := by
  rcases le_total s 0 with hs|hs
  · exact Thin.of_le (h.trans (shift_le x hs))
  refine ⟨(Icc 0 s).indicator (fun _ => s), ?_, ?_⟩
  · exact ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (measure_Icc_lt_top).ne)).integrableOn
  · intro t ht
    rcases le_or_gt t s with hts|hst
    · rw [indicator_of_mem (mem_Icc.mpr ⟨ht, hts⟩)]
      refine (call_anti _ _ ht).trans ?_
      rw [call_zero]
      refine (gap_mono_left h x).trans ?_
      rw [gap_eq_sub (le_shift _ hs), vol_shift_of_origin o, add_sub_cancel_left]
    · rw [indicator_of_notMem (fun hm => hst.not_ge (mem_Icc.mp hm).2), map_zero]
      exact (call_eq_zero.mpr (h.trans (shift_mono_right _ hst.le))).le

theorem same_shift (x : X) (s : ℝ) : Same x (shift x s) :=
  ⟨thin_of_shift o le_rfl, thin_of_shift o (shift_neg_cancel x s).ge⟩

theorem Strip.same (h : Strip x y s) : Same x y :=
  ⟨thin_of_shift o h.2, thin_of_shift o h.1⟩

end origin

namespace Component

def origin (o : X) : Component o := ⟨o, Same.refl o⟩

instance : Inhabited (Component o) := ⟨origin o⟩

@[simp] theorem val_origin : (origin o).val = o := rfl

theorem val_injective : Function.Injective (val (o := o)) := by
  intro x y h
  exact Component.ext h

instance : Lattice (Component o) := by
  letI : LE (Component o) := ⟨fun x y => x.val ≤ y.val⟩
  letI : LT (Component o) := ⟨fun x y => x.val < y.val⟩
  letI : Max (Component o) :=
    ⟨fun x y => ⟨x.val ⊔ y.val, by simpa using x.same.sup y.same⟩⟩
  letI : Min (Component o) :=
    ⟨fun x y => ⟨x.val ⊓ y.val, by simpa using x.same.inf y.same⟩⟩
  exact val_injective.lattice val Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem val_le {x y : Component o} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

@[simp] theorem val_sup (x y : Component o) : (x ⊔ y).val = x.val ⊔ y.val := rfl

@[simp] theorem val_inf (x y : Component o) : (x ⊓ y).val = x.val ⊓ y.val := rfl

variable [IsOrigin o]

private theorem hok (x : Component o) : liftH (realH (vol x.val)) = vol x.val := by
  obtain ⟨s, hs⟩ := x.same.2.gap_bounded
  obtain ⟨t, ht⟩ := x.same.1.gap_bounded
  have hl := (vol_sub_le_gap ..).trans hs
  have hu := (vol_sub_le_gap ..).trans ht
  rw [IsOrigin.vol_origin (o := o), zero_sub] at hl
  rw [IsOrigin.vol_origin (o := o), sub_zero] at hu
  exact liftH_realH (r := -s) (IsOrigin.vol_mem (o := o) _) (by simpa using neg_le_neg hl) hu

instance : Book (Component o) where
  vol x := realH (vol x.val)
  vol_strictMono := by
    intro x y h
    apply (strictMono_liftH (H := H)).lt_iff_lt.mp
    rw [hok, hok]
    exact vol_strictMono (show x.val < y.val from h)
  vol_sup_add_vol_inf := by
    intro x y
    apply (liftH_inj (H := H)).mp
    rw [map_add, map_add, hok, hok, hok, hok, val_sup, val_inf]
    exact vol_sup_add_vol_inf ..
  shift x s := ⟨shift x.val s, x.same.trans (same_shift o x.val s)⟩
  shift_zero _ := val_injective (shift_zero _)
  shift_shift _ _ _ := val_injective (shift_shift ..)
  shift_mono_left s _ _ h := val_le.mp (shift_mono_left s (val_le.mpr h))
  shift_mono_right _ _ _ h := val_le.mp (shift_mono_right _ h)
  vol_shift_sub _ _ _ := by
    apply (liftH_inj (H := H)).mp
    rw [map_sub, map_sub, hok, hok, hok, hok]
    exact vol_shift_sub ..
  vol_shift _ _ := by
    apply (liftH_inj (H := H)).mp
    rw [map_add, hok, hok]
    exact vol_shift_of_origin o ..

@[simp] theorem val_shift (x : Component o) (s : ℝ) : (shift x s).val = shift x.val s := rfl

theorem liftH_vol (x : Component o) : liftH (vol x) = vol x.val :=
  hok x

@[simp] theorem vol_origin : vol (origin o) = 0 := by
  apply (liftH_inj (H := H)).mp
  rw [map_zero, liftH_vol, val_origin, IsOrigin.vol_origin]

theorem liftH_gap (x y : Component o) : liftH (gap x y) = gap x.val y.val := by
  rw [gap, map_sub, liftH_vol, liftH_vol, val_sup]; rfl

theorem liftH_call (x y : Component o) (s : ℝ) : liftH (call x y s) = call x.val y.val s :=
  liftH_gap ..

instance : Light (Component o) where
  integrable_call x y := by
    obtain ⟨_, hf, bf⟩ := (x.same.symm.trans y.same).1
    refine hf.mono' (continuous_call ..).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (call_nonneg ..), ← liftH_le (H := H), liftH_call]
    exact bf s (le_of_lt hs)

instance : MetricSpace (Component o) := metric _

instance : Priced (Component o) := priced_metric

/-- Closed metric balls are also closed for gap convergence,
even in the ambient ledger. -/
theorem of_approx (x : Component o) (y : X) {R : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ z : Component o, dist x z ≤ R ∧
      gap z.val y ≤ liftH ε ∧ gap y z.val ≤ liftH ε) :
    ∃ z : Component o, z.val = y ∧ dist x z ≤ R := by
  let c (s : ℝ) := call x.val y s + call y x.val s
  have c0 (s) : 0 ≤ c s := add_nonneg (call_nonneg ..) (call_nonneg ..)
  have b (ε : ℝ) (hε : 0 < ε) : ∃ z : Component o, dist x z ≤ R ∧
      ∀ s, c s ≤ liftH (call x z s + call z x s + ε + ε) := by
    obtain ⟨z, hz, h₁, h₂⟩ := h ε hε
    refine ⟨z, hz, fun s => ?_⟩
    have k := call_triangle x.val z.val y s 0
    have l := call_triangle y z.val x.val 0 s
    rw [add_zero, call_zero] at k
    rw [zero_add, call_zero] at l
    rw [map_add, map_add, map_add, liftH_call, liftH_call]
    calc
      _ ≤ _ := add_le_add k l
      _ ≤ (call x.val z.val s + liftH ε) + (liftH ε + call z.val x.val s) :=
        add_le_add (add_le_add le_rfl h₂) (add_le_add h₁ le_rfl)
      _ = _ := by abel
  obtain ⟨z₀, hz₀, b₀⟩ := b 1 zero_lt_one
  let f s := realH (c s)
  have hf (s) : liftH (f s) = c s :=
    liftH_realH (r := 0)
      (HeightGroup.legal.add_mem
        (HeightGroup.legal.sub_mem (IsOrigin.vol_mem (o := o) _) (IsOrigin.vol_mem (o := o) _))
        (HeightGroup.legal.sub_mem (IsOrigin.vol_mem (o := o) _) (IsOrigin.vol_mem (o := o) _)))
      (by rw [map_zero]; exact c0 _) (b₀ s)
  have f0 (s) : 0 ≤ f s := by
    rw [← liftH_le (H := H), hf, map_zero]
    exact c0 _
  have fa : Antitone f := by
    intro a b h
    rw [← liftH_le (H := H), hf, hf]
    exact add_le_add (call_anti _ _ h) (call_anti _ _ h)
  have trunc (t) (ht : (0:ℝ) ≤ t) :
      ∫ s in (0:ℝ)..t, f s ≤ R^2 / 2 := by
    have hm : Continuous (fun ε : ℝ => R^2 / 2 + t*ε + t*ε) := by fun_prop
    suffices ∫ s in (0:ℝ)..t, f s ≤ R^2 / 2 + t*0 + t*0 by simpa
    refine ge_of_tendsto (hm.continuousWithinAt (s := Ioi 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨z, hz, bz⟩ := b ε hε
    have ci : IntervalIntegrable (fun s => call x z s + call z x s) volume 0 t :=
      ((continuous_call ..).add (continuous_call ..)).intervalIntegrable ..
    have cmp := intervalIntegral.integral_mono ht (fa.intervalIntegrable ..)
      ((ci.add intervalIntegrable_const).add intervalIntegrable_const)
      (show f ≤ fun s => call x z s + call z x s + ε + ε from fun s => by
        rw [← liftH_le (H := H), hf]; exact bz s)
    apply cmp.trans
    rw [intervalIntegral.integral_add (ci.add intervalIntegrable_const) intervalIntegrable_const,
      intervalIntegral.integral_add ci intervalIntegrable_const,
      intervalIntegral.integral_add ((continuous_call ..).intervalIntegrable ..)
        ((continuous_call ..).intervalIntegrable ..),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hdz := pow_le_pow_left₀ dist_nonneg hz 2
    rw [dist_sq_tail] at hdz
    linarith only [hdz, tail_sq_sub x z 0 t, tail_sq_sub z x 0 t,
      sq_nonneg (tail x z t), sq_nonneg (tail z x t)]
  have fi : IntegrableOn f (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (R^2 / 2) 0
      (fun _ => (fa.intervalIntegrable ..).1) tendsto_id ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simpa only [id_eq, Real.norm_of_nonneg (f0 _)] using trunc t ht
  have hs : Same x.val y :=
    ⟨⟨f, fi, fun s _ => (hf s).symm ▸ le_add_of_nonneg_right (call_nonneg ..)⟩,
     ⟨f, fi, fun s _ => (hf s).symm ▸ le_add_of_nonneg_left (call_nonneg ..)⟩⟩
  let z : Component o := ⟨y, x.same.trans hs⟩
  refine ⟨z, rfl, le_of_sq_le_sq ?_ (dist_nonneg.trans hz₀)⟩
  have hc (s) : call x z s + call z x s = f s := by
    rw [← liftH_inj (H := H), map_add, liftH_call, liftH_call, hf]
  simp only [Priced.dist_sq, hc]
  rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 fi tendsto_id)
  filter_upwards [eventually_ge_atTop 0] with t ht using trunc t ht

theorem complete_on {p : X → Prop} (h : Closeable p) :
    IsComplete {x : Component o | p x.val} := by
  intro f hf hp
  obtain ⟨hne, hc⟩ := Metric.cauchy_iff.mp hf
  have hp' : ∀ᶠ x in f, p x.val := le_principal_iff.mp hp
  obtain ⟨r, _, r0, hr⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hb (i : ℕ) : ∃ x : Component o, ∀ᶠ z in f, dist x z ≤ r i := by
    obtain ⟨s, hs, hs'⟩ := hc _ (r0 i)
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hs
    refine ⟨x, ?_⟩
    filter_upwards [hs] with _ hz using (hs' _ hx _ hz).le
  choose x hx using hb
  have hpair (i) : ∀ᶠ z in f, gap (x i).val z.val ≤ liftH (r i) ∧
      gap z.val (x i).val ≤ liftH (r i) := by
    filter_upwards [hx i] with z hz
    rw [← liftH_gap, ← liftH_gap, liftH_le, liftH_le]
    exact ⟨(gap_le_dist ..).trans hz, (gap_le_dist ..).trans ((dist_comm ..).le.trans hz)⟩
  obtain ⟨y, hy, hxy⟩ := h (fun i => (x i).val) r fun n => by
    obtain ⟨z, hz, hz'⟩ := (hp'.and ((eventually_all_finset (Finset.Iic n)).mpr
      fun i _ => hpair i)).exists
    exact ⟨z.val, hz, by simpa using hz'⟩
  have hit (i) : ∃ w : Component o, w.val = y ∧ dist (x i) w ≤ r i := by
    apply of_approx
    intro ε hε
    obtain ⟨j, hj⟩ := (hr.eventually (gt_mem_nhds (half_pos hε))).exists
    change r j < ε/2 at hj
    obtain ⟨z, hz, hz'⟩ := ((hx i).and (hpair j)).exists
    have b : (liftH (r j) : H) + liftH (r j) ≤ liftH ε := by
      rw [← map_add, liftH_le]
      linarith only [hj]
    exact ⟨z, hz, (gap_triangle ..).trans ((add_le_add hz'.2 (hxy j).1).trans b),
      (gap_triangle ..).trans ((add_le_add (hxy j).2 hz'.1).trans b)⟩
  obtain ⟨w, rfl, _⟩ := hit 0
  refine ⟨w, hy, ?_⟩
  rw [← tendsto_id', Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨i, hi⟩ := (hr.eventually (gt_mem_nhds (half_pos hε))).exists
  change r i < ε/2 at hi
  obtain ⟨v, hv, hv'⟩ := hit i
  rw [val_injective hv] at hv'
  filter_upwards [hx i] with z hz
  rw [dist_comm] at hz
  exact (dist_triangle z (x i) w).trans_lt (by linarith only [hi, hz, hv'])

theorem completeSpace (h : Closeable (fun _ : X => True)) :
    CompleteSpace (Component o) := by
  constructor
  intro f hf
  obtain ⟨x, _, hx⟩ := complete_on h f hf (by simp)
  exact ⟨x, hx⟩

end Component

/-! The mesoscopic heights use `OAI.Analysis.trim` to select admissible values. -/

open OAI.Analysis
variable {ι : Type*} (U : Ultrafilter ι)

instance : HeightGroup (RealGerm U) where
  liftH :=
    { (algebraMap ℝ (RealGerm U)).toAddMonoidHom with
      monotone' := (algebraMap_strictMono (α := ℝ) (RealGerm U)).monotone }
  strictMono_liftH := algebraMap_strictMono (α := ℝ) (RealGerm U)
  legal := (LinearMap.range (trimLinear U)).toAddSubgroup
  range_between := by
    rintro a b _ ⟨f, rfl⟩ hl hu
    exact ⟨_, (trim_bounded (a := a) (b := b) (f := f) (U := U) hl hu).symm⟩

theorem liftH_ht (r : ℝ) : (liftH r : RealGerm U) = algebraMap ℝ _ r := rfl

theorem trim_legal (f : ι → ℝ) : trim U f ∈ HeightGroup.legal := ⟨f, rfl⟩

end OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
