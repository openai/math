module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.CompatiblePairs
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Component

/-!
# Comparing call functions across places

The bounds on both orders of merging give upper bounds for call functions
under permitted transformations.
-/

@[expose] public noncomputable section

open OAI.Analysis

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Sampling ThermalPrice MetricComparison Matrix Filter

open ShiftedLattice

def Tilt (a : Bool) (x y : RealGerm cloud) (e : ℝ) : Prop :=
  y ≤ x + liftH e ∧ (a = false → x ≤ y + liftH e)

private lemma tilt_trim {a : Bool} {x y : ℕ → ℝ} {e : ℝ}
    (h : ∀ᶠ b in cloud, Favor a (x b) (y b) e) :
    Tilt a (trim cloud x) (trim cloud y) e := by
  rw [Tilt, liftH_ht, ← trim_const, ← trim_add, ← trim_add]
  exact ⟨trim_mono (h.mono fun _ hb => hb.1), fun ha => trim_mono (h.mono fun _ hb => hb.2 ha)⟩

lemma Tilt.favor {a : Bool} {x y e : ℝ}
    (h : Tilt a (liftH x) (liftH y) e) : Favor a x y e := by
  simpa only [Tilt, ← map_add, liftH_le, Favor] using h

private lemma strip_shift {Z H : Type*} [Lattice Z] [AddCommGroup H] [LinearOrder H]
    [IsOrderedAddMonoid H] [Ledger Z H] {x y : Z} {r : ℝ} (h : Strip x y r) (t : ℝ) :
    Strip (shift x t) y (|t| + r) := by
  apply Strip.trans _ h
  refine ⟨shift_mono_right _ (le_abs_self _), ?_⟩
  rw [shift_shift]
  exact (shift_zero x).symm.trans_le
    (shift_mono_right _ (neg_le_iff_add_nonneg'.mp (neg_le_abs _)))

variable {p : ℕ} [Fact p.Prime]
variable [HasFullValueGroup] {u : LocalPriceExtension p} {j : CalibrationProblem p} {f : SelectedScales j.plan} {w : Waist j.plan}
  {s : ArchimedeanPhases j f w} {d : PairedEvaluations u s} {a : Bool} {X : Rack}

omit [HasFullValueGroup] in
lemma surjA (g : PairedOperator f X) (i b) : Surj (g.panelArch i b) :=
  Onto.of_inverse _ ((g.arch i).forward b)

omit [HasFullValueGroup] in
lemma surjP (g : PairedOperator f X) (i b) : Surj (g.panelLoc i b) :=
  Onto.of_inverse _ (g.loc i b).val_inv

section A

variable [Sound]
omit [HasFullValueGroup]

def moveA (g : PairedOperator f X) (x : ArchimedeanLattices j f X) : ArchimedeanLattices j f X :=
  fun i => (x i).push _ _ (surjA g i)

private lemma moveA_mul (g h : PairedOperator f X) (x : ArchimedeanLattices j f X) :
    moveA (g*h) x = moveA g (moveA h x) :=
  funext fun i => (Lat.push_push _ _ _ _ _ (surjA h i) (surjA g i)).symm

lemma relativeA (g h : PairedOperator f X) (x y : ArchimedeanLattices j f X) (i) (t : ℝ) :
    call (moveA g x i) (moveA h y i) t = call (x i) (moveA (g⁻¹*h) y i) t := by
  rw [← PhA.calls (x i) _ (surjA g i)]
  change _ = call _ (moveA g (moveA (g⁻¹*h) y) i) t
  rw [← moveA_mul, mul_inv_cancel_left]
  rfl

end A

section P

variable [ValuedLatticeLaws]

def moveP (g : PairedOperator f X) (x : LocalLattices d X) : LocalLattices d X :=
  fun i => (x i).push _ _ (surjP g i)

private lemma moveP_mul (g h : PairedOperator f X) (x : LocalLattices d X) :
    moveP (g*h) x = moveP g (moveP h x) :=
  funext fun i => (ValuedLattice.push_push _ _ _ _ _ (surjP h i) (surjP g i)).symm

lemma relativeP (g h : PairedOperator f X) (x y : LocalLattices d X) (i) (t : ℝ) :
    call (moveP g x i) (moveP h y i) t = call (x i) (moveP (g⁻¹*h) y i) t := by
  rw [← PhP.calls (x i) _ (surjP g i)]
  change _ = call _ (moveP g (moveP (g⁻¹*h) y) i) t
  rw [← moveP_mul, mul_inv_cancel_left]
  rfl

lemma moveP_same {g h : PairedOperator f X} (e : g.EventuallyEqLocal h) (x : LocalLattices d X) :
    ∀ᶠ i in f.V, moveP g x i = moveP h x i :=
  e.mono fun _ hi => ValuedLattice.push_congr _ (hi.mono fun _ hb => congrArg _ hb)

end P

lemma stripA [Sound] {x : ArchimedeanLattices j f X} {r : ℝ} (hx : ∀ i, Strip (x i) (origin ..) r)
    {g : PairedOperator f X} (hg : (d.scope a).ok g) :
    ∃ R, ∀ᶠ i in f.V, Strip (moveA g x i) (origin ..) R := by
  obtain ⟨c,h⟩ := hg.1.mild_arch
  obtain ⟨e,k⟩ := hg.2.mild_arch
  refine ⟨r + max c e,?_⟩
  filter_upwards [h.relax (le_max_left c e), k.relax (le_max_right c e)] with i hi ki
  exact PhA.strip (surjA g i) (g.arch i).forward hi ki (hx i)

lemma stripP [ValuedLatticeLaws] {x : LocalLattices d X} {r : ℝ} (hx : ∀ i, Strip (x i) (originₚ ..) r)
    {g : PairedOperator f X} (hg : (d.scope a).ok g) :
    ∃ R, ∀ᶠ i in f.V, Strip (moveP g x i) (originₚ ..) R := by
  obtain ⟨c,h⟩ := hg.1.mild_loc
  obtain ⟨e,k⟩ := hg.2.mild_loc
  refine ⟨r + max c e,?_⟩
  filter_upwards [h.relax (le_max_left c e), k.relax (le_max_right c e)] with i hi ki
  exact PhP.strip (surjP g i) (fun b => (g.loc i b).val_inv) hi ki (hx i)

variable [Sound] [ValuedLatticeLaws]
variable {x y : ArchimedeanLattices j f X} {z w' : LocalLattices d X} {r v : ℝ}
  {g h : PairedOperator f X} {ε : ℝ}

private lemma tilt_gap (hs : j.plan.Sized X)
    (hx : ∀ i, Strip (x i) (origin ..) r)
    (hz : ∀ i, Strip (z i) (originₚ ..) r)
    (hy : ∀ i, Strip (y i) (origin ..) v)
    (hw : ∀ i, Strip (w' i) (originₚ ..) v)
    (cx : Compat d x z) (cy : Compat d y w')
    (hg : d.Allowed a g) (hε : 0 < ε) :
    ∀ᶠ i in f.V,
      Tilt a (gap (moveA g x i) (y i)) (gap (moveP g z i) (w' i)) ε := by
  obtain ⟨M,m⟩ := hg
  obtain ⟨t,ft,tStep⟩ := cx
  obtain ⟨q,fq,qStep⟩ := cy
  have neg := score ft fq hs (legalZero d X) (half_pos hε)
  rw [(runZero d X).1, (runZero d X).2] at neg
  filter_upwards [tStep,qStep,m.arch.tiny (-v-r),m.loc.tiny (-v-r),
    score ft fq hs m.toLegal (half_pos hε), neg] with i ti qi ta tp pos neg
  obtain ⟨u₁,u₂,h₁,h₂,e₁,e₂⟩ := ti
  obtain ⟨v₁,v₂,k₁,k₂,s₁,s₂⟩ := qi
  rw [moveA,moveP,h₁,h₂,k₁,k₂,
    PhA.gap_price u₁ v₁ (surjA g i) (N := d.runArch M i) (h₁ ▸ hx i) (k₁ ▸ hy i) ta,
    PhP.gap_price u₂ v₂ (surjP g i) (N := d.runLoc M i) (h₂ ▸ hz i) (k₂ ▸ hw i) tp]
  apply tilt_trim
  filter_upwards [pos, neg] with b pb nb
  rw [e₁,e₂,s₁,s₂] at pb nb
  exact pb.sub nb

lemma tilt_call (hs : j.plan.Sized X)
    (hx : ∀ i, Strip (x i) (origin ..) r)
    (hz : ∀ i, Strip (z i) (originₚ ..) r)
    (hy : ∀ i, Strip (y i) (origin ..) v)
    (hw : ∀ i, Strip (w' i) (originₚ ..) v)
    (cx : Compat d x z) (cy : Compat d y w')
    (hg : (d.scope a).ok g) (hh : (d.scope a).ok h) (t : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in f.V,
      Tilt a (call (moveA g x i) (moveA h y i) t)
        (call (moveP g z i) (moveP h w' i) t) ε := by
  filter_upwards [tilt_gap hs hy hw
    (fun i => strip_shift (hx i) t) (fun i => strip_shift (hz i) t)
    cy (cx.shift t) (hg.2.mul hh.1) hε] with i hi
  rw [relativeA, relativeP]
  exact hi

end OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry
