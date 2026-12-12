module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.FormBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.Lamination

/-!
# Coin

Extraction of the dial in raw coordinates, uniqueness in one orbit formula
(for a fixed primitive), restriction to special, meter algebra.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter SurfaceEnergy MeasureTheory
open scoped Topology ComplexConjugate Matrix.Norms.Frobenius ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Dial.eq_of_bill (D D' : Dial E) (h : ∀ x y, D.bill x y = D'.bill x y) : D = D' := by
  have sq (x) : D.p x x = D'.p x x := by
    simpa [bill] using h x 0
  have hp : D.p = D'.p := by
    ext x y
    have := sq (x + y)
    simp only [map_add, add_apply] at this
    rw [sq x, sq y, D.symm y x, D'.symm y x] at this
    linarith
  have hb : D.b = D'.b := by
    ext x y
    simpa [bill,hp] using h x y
  cases D; cases D'
  congr

def pin := 𝓝 (0 : ℂ) ⊓ ae volume

instance : pin.NeBot := by
  refine inf_neBot_iff.mpr fun s hs t ht => ?_
  have : ∃ᵐ x ∂volume, x ∈ s :=
    frequently_ae_iff.mpr (volume.measure_pos_of_mem_nhds hs).ne'
  exact (this.and_eventually (eventually_mem_set.mpr ht)).exists

lemma pin_le_ae {s} (h : IsOpen s) (h0 : (0 : ℂ) ∈ s) : pin ≤ ae (volume.restrict s) := by
  apply le_def.mpr
  intro t ht
  have := (ae_restrict_iff' h.measurableSet).mp (show ∀ᵐ z ∂volume.restrict s, z ∈ t from ht)
  apply mem_of_superset (mem_inf_iff.mpr ⟨_,h.mem_nhds h0,_,this,rfl⟩)
  exact fun _ h => h.2 h.1

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "F" => Matrix ι ι ℂ

lemma Dot.patch {S : Set F} {g L} (d : Dot S g L) :
    ∃ s : Set ℂ, IsOpen s ∧ 0 ∈ s ∧ ContDiffOn ℝ ∞ g s ∧ Set.MapsTo g s S := by
  obtain ⟨u,h,k⟩ := d.smooth.contDiffOn (m := ∞) le_top (by simp)
  obtain ⟨s,i,o,r⟩ := mem_nhds_iff.mp (inter_mem h d.ok)
  exact ⟨s,o,r,k.mono (fun _ m => (i m).1),fun _ m => (i m).2⟩

lemma Dot.left_eval {S : Set F} {g L} (d : Dot S g L) (v) : left g 0 v = L v := by
  change (g 0)⁻¹ * fderiv ℝ g 0 v = _
  rw [d.base,inv_one,one_mul,d.jet.fderiv]

lemma Dial.left_ct (D : Dial E) (pr : F →L[ℝ] E) {g : ℂ → F} {z}
    (f : ContDiffAt ℝ 1 g z) (d : (g z).det ≠ 0) :
    ContinuousAt (fun w => D.bill (pr (left g w 1)) (pr (left g w Complex.I))) z := by
  have ct (v) : ContinuousAt (fun w => pr (left g w v)) z := by
    refine pr.continuous.continuousAt.comp ?_
    have ci := continuousAt_matrix_inv (g z) (by
      simpa [ContinuousAt, Ring.inverse_eq_inv'] using continuousAt_inv₀ d)
    exact (ci.comp f.continuousAt).mul
      ((f.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const)
  have b : Continuous (fun p : E × E => D.bill p.1 p.2) := by unfold Dial.bill; fun_prop
  have c := (b.tendsto _).comp ((ct 1).tendsto.prodMk_nhds (ct Complex.I))
  exact c

section
variable [Digit] {A : Arena} {t : Therm}

lemma OrbitDensityFormula.pin {S pr} {x : ComplexState A t ι} {B} {D : Dial E}
    (M : OrbitDensityFormula S pr x B D) {g L} (d : Dot S g L) :
    Tendsto (B.cost (fun z => x.wire (g z))) pin (𝓝 (D.bill (pr (L 1)) (pr (L Complex.I)))) := by
  rw [← d.left_eval, ← d.left_eval Complex.I]
  have t := D.left_ct pr (d.smooth.of_le le_top) (by rw [d.base]; exact vet_one)
  refine (t.tendsto.mono_left inf_le_left).congr' ?_
  obtain ⟨s,o,r,k,l⟩ := d.patch
  have j := M o g k l
  exact (j.filter_mono (pin_le_ae o r)).mono fun _ h => h.symm

lemma OrbitDensityFormula.eq_gl {x : ComplexState A t ι} {B D D'}
    (h : OrbitDensityFormula general glCoord x B D)
    (k : OrbitDensityFormula general glCoord x B D') : D = D' := by
  refine D.eq_of_bill D' fun a b => ?_
  let d := Dot.gl (plane a b)
  have t : D.bill (plane a b 1) (plane a b Complex.I) = D'.bill (plane a b 1) (plane a b Complex.I) := by
    have := tendsto_nhds_unique (h.pin d) (k.pin d)
    exact this
  simpa using t

lemma OrbitDensityFormula.eq_su {x : ComplexState A t Bool} {B D D'}
    (h : OrbitDensityFormula special suCoord x B D)
    (k : OrbitDensityFormula special suCoord x B D') : D = D' := by
  refine D.eq_of_bill D' fun a b => ?_
  let d := Dot.su (plane a b)
  simpa [CyclicCoordinates.read_lift] using tendsto_nhds_unique (h.pin d) (k.pin d)

lemma OrbitDensityFormula.gl_su {x : ComplexState A t Bool} {B D D'}
    (h : OrbitDensityFormula general glCoord x B D)
    (k : OrbitDensityFormula special suCoord x B D') (a b) :
    D.bill (CyclicCoordinates.lift a) (CyclicCoordinates.lift b) = D'.bill a b := by
  let d := Dot.su (plane a b)
  simpa [CyclicCoordinates.read_lift,glCoord] using! tendsto_nhds_unique (h.pin d.su_gl) (k.pin d)

end

lemma l_eq (α γ : ℝ) (z : ℂ) : l α γ z = twoByTwo 0 (α*z) (γ*conj z) 0 := by
  ext (_|_) (_|_) <;> rfl

lemma l_combo (α γ : ℝ) (z : ℂ) :
    l α γ z = α • l 1 0 z + γ • l 0 1 z := by
  ext (_|_) (_|_) <;> simp [l]

lemma l_add (α γ β δ : ℝ) (z : ℂ) :
    l (α+β) (γ+δ) z = l α γ z + l β δ z := by
  ext (_|_) (_|_) <;> simp [l,add_mul]

lemma l_scale (α γ c : ℝ) (z : ℂ) :
    l (c*α) (c*γ) z = c • l α γ z := by
  ext (_|_) (_|_) <;> simp [l,mul_assoc]

lemma l_lift (z : ℂ) : CyclicCoordinates.lift (z,0) = l 1 1 z := by
  apply Matrix.ext
  rintro (_|_) (_|_) <;> apply Complex.ext <;> simp [l,CyclicCoordinates.lift,twoByTwo]

lemma read_l (z : ℂ) : suCoord (l 1 1 z) = (z,0) := by rw [← l_lift, CyclicCoordinates.read_lift]

lemma test_gl (α γ : ℝ) : Test general α γ := by
  have t (v : Two) : Velocity general v :=
    ⟨_,by simp,.of_forall fun _ => vet_exp _,MExp.deriv_zero ℝ v⟩
  exact ⟨t _,t _⟩

lemma test_su : Test special 1 1 := by
  have t (v : ℂ) : Velocity special (l 1 1 v) := by
    rw [← l_lift]
    exact ⟨_,by simp,.of_forall (CyclicCoordinates.exp_valid' _),MExp.deriv_zero ℝ _⟩
  exact ⟨t _,t _⟩

lemma Dial.bill_combo (D : Dial E) (x y z w) (a b : ℝ) :
    D.bill (a • x + b • z) (a • y + b • w) =
      a^2 * D.bill x y + b^2 * D.bill z w +
        a*b * (D.bill (x+z) (y+w) - D.bill x y - D.bill z w) := by
  simp [bill]
  ring

lemma probe_combo (D : Dial Two) (α γ : ℝ) :
    probe D α γ =
      α^2 * probe D 1 0 + γ^2 * probe D 0 1 +
        α*γ * (probe D 1 1 - probe D 1 0 - probe D 0 1) := by
  unfold probe
  rw [l_combo α γ 1, l_combo α γ Complex.I, D.bill_combo, ← l_add, ← l_add,
    zero_add,add_zero]

lemma probe_scale (D : Dial Two) (α γ c : ℝ) :
    probe D (c*α) (c*γ) = c^2 * probe D α γ := by
  unfold probe
  rw [l_scale, l_scale, D.bill_scale]

variable [Digit] {A : Arena} {t : Therm} {a b : ComplexState A t Unit}

lemma probe_gl_su {B D D'}
    (h : OrbitDensityFormula general glCoord (pair a b) B D)
    (k : OrbitDensityFormula special suCoord (pair a b) B D') :
    probe D 1 1 = suProbe D' := by
  rw [probe, suProbe, read_l, read_l, ← h.gl_su k, l_lift,l_lift]

variable [A.FlagInterpolation] [A.Fold] [A.Spry] {P : PairGauge}

lemma match_M (hP : Matches P) (h : Edge a b) {B D} (hB : Appraisal B)
    (M : OrbitDensityFormula general glCoord (pair a b) B D) :
    P.M a b = probe D :=
  funext fun _ => funext fun _ => (hP a b h.1 h.2.1 B hB).byGL h.2.2 D M _ _

lemma match_H (hP : Matches P) (h : Arc a b) {B D} (hB : Appraisal B)
    (M : OrbitDensityFormula special suCoord (pair a b) B D) :
    P.H a b = suProbe D :=
  (hP a b h.1 h.2.1 B hB).bySU h.2.2 D M

variable [Cabin]

lemma Edge.probe (h : Edge a b) (hP : Matches P) :
    ∃ D, P.M a b = probe D := by
  obtain ⟨D,M⟩ := formulas.gl h.2.2 tariff
  exact ⟨_,match_M hP h tariff M.bill⟩

lemma meterAt (hP : Matches P) : MeterAt (A := A) (t := t) P where
  psd h α γ := by
    obtain ⟨D,e⟩ := h.probe hP
    rw [e]
    exact D.bill_nonneg ..
  quadratic h α γ := by
    obtain ⟨D,e⟩ := h.probe hP
    rw [PairGauge.X, PairGauge.Y, PairGauge.H, e]
    exact probe_combo ..
  nonneg h := by
    obtain ⟨D,M⟩ := formulas.su h.2.2 tariff
    rw [match_H hP h tariff M.bill]
    exact D.bill_nonneg ..
  seminorm h := by
    obtain ⟨D,e⟩ := h.probe hP
    have z : probe D 0 0 = 0 := by simpa using probe_scale D 1 1 0
    rw [e,z]
    exact ⟨Real.sqrt_zero, fun α γ => ⟨Real.sqrt_nonneg _, fun c => by
      rw [probe_scale, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]⟩⟩
  triangle h α γ β δ := by
    obtain ⟨D,e⟩ := h.probe hP
    rw [e, probe,l_add,l_add]
    exact D.triangle ..

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
