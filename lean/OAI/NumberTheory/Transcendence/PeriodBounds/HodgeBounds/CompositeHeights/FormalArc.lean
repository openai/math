module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Axes
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Syntax


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

open VolumeComparison Puiseux MarkedSystems PuiseuxBounds HahnSeries

variable {A : Type} [CommRing A] {G : Type} [Group G] {m : Option (Sheet A)}
  {C : PuncturedLineData A} {c : A} {b : A →+* qbar} {F : Torsor C.B G} {u : Polynomial qbar} {e : ℕ+}

variable {σ : qbar →+* ℂ} {s z : ℂ}

lemma absolute_curve : Absolute σ (fuse s z) (curve e u) := by
  rw [curve_sum]
  exact absolute_sum _ _ fun i _ => absolute_single _ fun j _ => pin_nonneg _ _ j

lemma eval_curve : eval σ (fuse s z) (curve e u) = u.eval₂ σ (z^e.val) := by
  rw [curve_sum, eval_sum _ _ fun i _ => absolute_single _ fun j _ => pin_nonneg _ _ j]
  simp [mon, Polynomial.eval₂, Polynomial.sum, zpow_mul]

/-- Independence via exponent support. -/
def Silent {K : Type} [Zero K] (j : Bool) (f : Puiseux Bool K) : Prop :=
  ∀ i ∈ f.support, i j = 0

lemma Silent.eval_zero {f} (h : Silent false f) :
    eval σ (fuse 0 z) f = σ (f.coeff 0) := by
  rw [eval, tsum_eq_single 0]
  · simp [term]
  intro i hi
  by_cases hi' : f.coeff i = 0
  · simp [term, hi']
  have hi₂ : i false = 0 := h i hi'
  have hi₁ : i true ≠ 0 := fun H => hi (by ext ⟨⟩; exact hi₂; exact H)
  simp [term, mon, hi₂, zero_zpow _ hi₁]

lemma gx_start (x : A) : (gx m b x).coeff 0 = b x ∧ Silent false (gx m b x) := by
  unfold gx
  split
  · rename_i h
    exact ⟨h.choose_spec.coeff_zero x, fun i hi => (h.choose_spec.support x i hi).2⟩
  · simp [C_apply, Silent]
    intro i hi
    by_cases hi' : i = 0
    · simp [hi']
    simp [hi'] at hi

/-- Evaluation projects to this base point (when absolute). -/
def Tuning (m : Option (Sheet A)) (b : A →+* qbar) (σ : qbar →+* ℂ) (s : ℂ)
    (y : A →+* ℂ) : Prop :=
  ∀ z x, eval σ (fuse s z) (gx m b x) = y x

lemma tune_zero : Tuning m b σ 0 (σ.comp b) := by
  intro z x
  rw [(gx_start x).2.eval_zero, (gx_start x).1]
  rfl

lemma tune_disk [Algebra ℚ A] (laws : MotionLaws A m) {a : ℝ} {y}
    (hy : Disk m (σ.comp b) a y) (hs : ‖s‖ < a) :
    Tuning m b σ s (y s) :=
  fun z x => (laws.arch hy hs z x).2

/-- A formal branch over the arc. -/
@[ext] structure Reed (m : Option (Sheet A)) (C : PuncturedLineData A) (c : A) (b : A →+* qbar)
    (F : Torsor C.B G) (u : Polynomial qbar) (e : ℕ+) where
  π : F →+* Puiseux Bool qbar
  base (x : A) : π (algebraMap C.B F (algebraMap A C.B x)) = gx m b x
  line : π (algebraMap C.B F C.w) = gx m b c + curve e u

namespace Reed

variable (r : Reed m C c b F u e)

def push (g : G) : Reed m C c b F u e where
  π := F.push g r.π
  base x := by rw [Torsor.push_apply, AlgEquiv.commutes, r.base]
  line := by rw [Torsor.push_apply, AlgEquiv.commutes, r.line]

@[simp] lemma push_π (g : G) : (r.push g).π = F.push g r.π := rfl

def Safe (σ : qbar →+* ℂ) (s z : ℂ) : Prop :=
  ∀ f : F, Absolute σ (fuse s z) (r.π f)

variable {r}

def Safe.hear (h : r.Safe σ s z) : F →+* ℂ :=
  (evalRingHom σ (fuse s z)).comp (r.π.codRestrict (absoluteRing ..) h)

lemma Safe.hear_apply (h : r.Safe σ s z) (f : F) :
    h.hear f = eval σ (fuse s z) (r.π f) := rfl

lemma Safe.push (h : r.Safe σ s z) (g : G) : (r.push g).Safe σ s z :=
  fun f => h (F.act g⁻¹ f)

lemma Safe.hear_push (h : r.Safe σ s z) (g : G) :
    (h.push g).hear = F.push g h.hear := rfl

variable {y : A →+* ℂ}

lemma Safe.hear_base (h : r.Safe σ s z) (hy : Tuning m b σ s y) (x : A) :
    h.hear (algebraMap C.B F (algebraMap A C.B x)) = y x := by
  rw [Safe.hear_apply, r.base, hy]

lemma Safe.hear_line (h : r.Safe σ s z) (hy : Tuning m b σ s y) :
    h.hear (algebraMap C.B F C.w) = y c + u.eval₂ σ (z^e.val) := by
  have hc : Absolute σ (fuse s z) (gx m b c) := by rw [← r.base]; exact h _
  rw [Safe.hear_apply, r.line, eval_add hc absolute_curve, hy, eval_curve]

end Reed

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights
