module

public import OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Veronese
public import OAI.NumberTheory.Transcendence.Schanuel.WeightCut.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Register.PushPull
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Windows

/-!
# Web cylindrical shifts

On a web orbit of a tight plate, in the interval below marker, we prove
shift symmetry of the finite window: needed for the Tube Principle.

More precisely, parameters bounded on full plates give shifts with
subpower entries. By quietness of the base plate, shifts differing
just by tiny noise in one parameter have arrows in both directions as
though there were no noise. When the noiseless shift difference is
an integer divided by the pitch, those arrows are weight-twistings of
integral shifts. Hence they descend to the window strongly enough to
identify objects via integral shifts (acting by permutations on labels).

Main result: `hedge_shift`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder

open Growth MovingFlags Register FullRegister WeightCut Filter
open scoped Alphabet Matrix

variable {ι : Type} {M : DigitScale ι} {d : ℕ}

/-! ## Web orbits -/

/-- Small (subpower) parameters. -/
def SmallParam (M : DigitScale ι) (v : Fin d → UltraGerm M.U ℂ) : Prop :=
  ∀ j, M.K.log.Sub (v j)

/-- Web shift of a tray. -/
def act [StateSpace.Facts] (x : FullRegister M (Tips d)) (v : Fin d → UltraGerm M.U ℂ) :
    FullRegister M (Tips d) :=
  push (web v) x

variable {v u : Fin d → UltraGerm M.U ℂ}

lemma SmallParam.add (hv : SmallParam M v) (hu : SmallParam M u) :
    SmallParam M (v+u) :=
  fun j => (hv j).add (hu j)

lemma SmallParam.neg (hv : SmallParam M v) : SmallParam M (-v) :=
  fun j => (hv j).neg

lemma SmallParam.sub (hv : SmallParam M v) (hu : SmallParam M u) :
    SmallParam M (v-u) :=
  fun j => (hv j).sub (hu j)

lemma small_single (j : Fin d) {z : UltraGerm M.U ℂ} (hz : M.K.log.Sub z) :
    SmallParam M (Pi.single j z) := by
  intro k
  by_cases h : k = j
  · simpa [h] using hz
  · rw [Pi.single_eq_of_ne h]
    exact M.K.log.good_zero

lemma SmallParam.mat (hv : SmallParam M v) : M.Small (web v) := by
  intro s t
  rw [web_apply]
  split
  · exact Subring.prod_mem M.K.log.subRing (f := v) (t := t \ s) (fun j _ => hv j)
  · exact M.K.log.good_zero

lemma SmallParam.gl (hv : SmallParam M v) : M.SmallGL (web v) (web (-v)) :=
  ⟨⟨by rw [← web_add, add_neg_cancel, web_zero],
    by rw [← web_add, neg_add_cancel, web_zero]⟩, hv.mat, hv.neg.mat⟩

/-- Parameter assembled from a sequence. -/
def param (M : DigitScale ι) (v : ι → Fin d → ℂ) (j : Fin d) : UltraGerm M.U ℂ :=
  seqGerm M.U (fun i => v i j)

lemma small_param (M : DigitScale ι) {v : ι → Fin d → ℂ} {L : ℝ}
    (hv : ∀ᶠ i in M.U, ∀ j, ‖v i j‖ ≤ L) : SmallParam M (param M v) :=
  fun j => M.K.log.sub_of_bounded L (hv.mono fun _ h => h j)

lemma flicker_web {R : Type*} [CommSemiring R] (l : Ultrafilter ι) (v : ι → Fin d → R) :
    matrixGerm l (fun i => web (v i)) = web (fun j => seqGerm l (fun i => v i j)) := by
  let w (j : Fin d) (i : ι) := v i j
  rw [show (fun j => seqGerm l (fun i => v i j)) = (Germ.coeRingHom l.toFilter) ∘ w from rfl,
    web_map]
  ext s t
  rw [Matrix.map_apply, matrixGerm_apply]
  change (Germ.coeRingHom _ : (ι → R) →+* _) _ = _
  congr 1
  funext i
  exact congrArg (fun A => A s t) (web_map (Pi.evalRingHom (fun _ : ι => R) i) w)

lemma web_param (M : DigitScale ι) (v : ι → Fin d → ℂ) :
    web (param M v) = matrixGerm M.U (fun i => web (v i)) :=
  (flicker_web ..).symm

lemma continuous_web (d : ℕ) : Continuous (web (R := ℂ) (d := d)) := by
  refine continuous_matrix fun s t => ?_
  simp only [web_apply]
  split
  · exact continuous_finsetProd _ fun j _ => continuous_apply j
  · exact continuous_const

/-- Cube weights. -/
abbrev wt (s : Tips d) : ℕ := (rank s).val

lemma wt_le {d R : ℕ} (hR : d ≤ R) (s : Tips d) : wt s ≤ R := by
  unfold wt; omega

lemma turn_web (v : Fin d → UltraGerm M.U ℂ) :
    (dial M.K).turn wt wt (web v) = web (fun j => v j / (dial M.K).base.val) := by
  ext s t
  rw [WeightScale.turn_apply, Units.val_inv_eq_inv_val, inv_pow, mul_assoc,
    inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ (Units.ne_zero _)), mul_comm (_ ^ wt s)]
  convert web_scale (fun j => v j / (dial M.K).base.val) (dial M.K).base.val s t using 1
  simp

/-- Dyadic frequency. -/
abbrev pitch (M : DigitScale ι) (i : ι) : ℝ := 2 ^ tick (M.k i)

lemma pitch_grows (M : DigitScale ι) : Tendsto (pitch M) M.U atTop :=
  power_tendsto.comp M.K.grows

lemma small_update (M : DigitScale ι) (j : Fin d)
    {v : ι → Fin d → ℂ} {L : ℝ} (hv : ∀ i j, ‖v i j‖ ≤ L)
    {w : ι → ℂ} (hw : ∀ i, ‖w i‖ ≤ L) :
    SmallParam M (param M fun i => Function.update (v i) j (w i)) := by
  refine small_param M (L := L) (.of_forall fun i k => ?_)
  by_cases h : k = j
  · simpa [h] using hw i
  · simpa [h] using hv i k

lemma update_diff (M : DigitScale ι) (j : Fin d) (v : ι → Fin d → ℂ)
    (w w' : ι → ℂ) :
    param M (fun i => Function.update (v i) j (w i)) -
      param M (fun i => Function.update (v i) j (w' i)) =
        Pi.single j (seqGerm M.U (w-w')) := by
  funext k
  by_cases h : k = j <;> simp [h, param]

private abbrev wind (M : DigitScale ι) (n : ι → ℤ) : UltraGerm M.U ℂ :=
  seqGerm M.U (fun i => n i / pitch M i)

private def gust (j : Fin d) (n : ℤ) : GL (Tips d) ℤ :=
  webGL (.ofAdd (Pi.single j n))

private lemma gust_inv (j : Fin d) (n : ℤ) :
    (gust j n)⁻¹ = gust j (-n) := by
  rw [gust, gust, ← map_inv, ← ofAdd_neg, Pi.single_neg]

private lemma turn_gust (M : DigitScale ι) (j : Fin d) (n : ι → ℤ) :
    (dial M.K).turn wt wt
      ((matrixGerm M.U (fun i => (gust j (n i)).val)).map (glow M.U)) =
        web (Pi.single j (wind M n)) := by
  simp only [gust, webGL_val]
  rw [flicker_web, ← web_map, turn_web]
  congr 1
  funext k
  rw [Function.comp_apply, dial_val]
  by_cases h : k = j
  · simp only [h, Pi.single_eq_same]
    apply Germ.coe_eq.mpr
    refine .of_forall fun i => ?_
    simp [pitch]
  · simp only [Pi.single_eq_of_ne h]
    change glow M.U 0 / _ = _
    rw [map_zero, zero_div]

private lemma noise (M : DigitScale ι) {w w' : ι → ℂ} {n : ι → ℤ}
    (hs : ∀ i, ‖w i - w' i - n i / pitch M i‖ ≤ Real.exp (-pitch M i)) :
    M.K.Tiny (seqGerm M.U (w-w') - wind M n) := by
  apply (M.K.tiny_seqGerm (fun i => w i - w' i - n i / pitch M i)).mpr
  intro c _
  filter_upwards [M.K.grows.eventually (power_lower c)] with i hi
  rw [neg_mul]
  exact (hs i).trans (Real.exp_le_exp.mpr (neg_le_neg hi))

lemma single_tiny {z : UltraGerm M.U ℂ} (hz : M.K.Tiny z) (j : Fin d) :
    M.K.All .tiny (web (Pi.single j z) - 1) := by
  intro s t
  rw [Matrix.sub_apply, Matrix.one_apply]
  by_cases h : s = t
  · rw [ite_eq_left h, h, web_self, sub_self]
    exact M.K.good_zero
  · rw [ite_eq_right h, sub_zero, web_single_ne _ _ _ _ h]
    split
    · exact hz
    · exact M.K.good_zero

open Growth.LimitState

variable [StateSpace.Facts] [DigitScale.Facts]
variable {x : FullRegister M (Tips d)}

lemma band_act (hx : Band 0 1 x) (v) : Band 0 1 (act x v) :=
  band_push _ hx

lemma act_add (x : FullRegister M (Tips d))
    (hv : SmallParam M v) (hu : SmallParam M u) :
    act x (v+u) = act (act x u) v := by
  unfold act
  rw [web_add, push_mul hv.mat hu.mat]

/-- For a tight plate this follows by suppression. -/
def Quiet (x : FullRegister M (Tips d)) : Prop :=
  ∀ g, M.K.All .tiny g → Arrow g x x

private lemma quiet_wind (hq : Quiet x)
    (hv : SmallParam M v) (hu : SmallParam M u) (j : Fin d) (n : ι → ℤ)
    {z : UltraGerm M.U ℂ} (hz : M.K.Tiny z)
    (e : v - u = Pi.single j (wind M n) + Pi.single j z) :
    M.Small (web (Pi.single j (wind M n))) ∧
      Arrow (web (Pi.single j (wind M n))) (act x u) (act x v) := by
  have hz' := small_single j ((hz.toLow.stepDn M.sep).toLow.toSub)
  have hw : SmallParam M (Pi.single j (wind M n)) := by
    rw [← sub_eq_of_eq_add e]
    exact (hv.sub hu).sub hz'
  have q : Arrow (web (-(Pi.single j z))) x x := by
    rw [← Pi.single_neg, ← sub_add_cancel (web _) 1]
    exact (hq _ (single_tiny hz.neg j)).add (Arrow.one x)
  refine ⟨hw.mat, (arrow_from_push hu.mat hw.mat (push_lower _ _)).mpr ?_⟩
  rw [← web_add, ← sub_eq_of_eq_add e,
    show v - u - Pi.single j z + u = v + -(Pi.single j z) by abel, web_add]
  exact (arrow_push ..).mul q hv.mat hz'.neg.mat

lemma act_le_marker (hx : x ≤ marker M _) (hv : SmallParam M v) :
    act x v ≤ marker M _ :=
  ((arrow_marker M hv.mat).weaken hx le_rfl).push_le (band_marker ..).lower

variable [Contract] {R : ℕ}

private lemma wind_map (hR : d ≤ R)
    (hx : Band 0 1 x) (hx' : x ≤ marker M _) (hq : Quiet x)
    (hv : SmallParam M v) (hu : SmallParam M u) (j : Fin d) (n : ι → ℤ)
    {z : UltraGerm M.U ℂ} (hz : M.K.Tiny z)
    (e : v - u = Pi.single j (wind M n) + Pi.single j z) :
    Map (fun i => ⇑((ComplexDigits.iDual _ (gust j (n i)))⁻¹))
      (wcut M R wt (act x v)) (wcut M R wt (act x u)) := by
  obtain ⟨hm, h⟩ := quiet_wind hq hv hu j n hz e
  rw [← turn_gust] at hm h
  have a := arrow_wcut (wt_le hR) (wt_le hR) (band_act hx _) (band_act hx _)
    (act_le_marker hx' hu) (act_le_marker hx' hv) hm h
  apply a.map.congr_eventually
  exact (q_glow M.U (outer M R) (fun i => (gust j (n i)).val)).mono fun _ hi => congrFun hi

/-- Field of cut objects on sequences of parameters. -/
abbrev hedge (R : ℕ) (x : FullRegister M (Tips d)) (v : ι → Fin d → ℂ) :=
  wcut M R wt (act x (param M v))

/-- Cylindrical shifts for the Tube principle. -/
lemma hedge_shift (hR : d ≤ R)
    (hx : Band 0 1 x) (hx' : x ≤ marker M _) (hq : Quiet x) (j : Fin d) :
    ∃ g : ∀ i, Equiv.Perm (ComplexDigits (outer M R i) (Tips d)),
    ∀ (v : ι → Fin d → ℂ) (L : ℝ), (∀ i j, ‖v i j‖ ≤ L) →
    ∀ (w w' : ι → ℂ) (n : ι → ℤ),
      (∀ i, ‖w i‖ ≤ L) → (∀ i, ‖w' i‖ ≤ L) →
      (∀ i, ‖w i - w' i - n i / pitch M i‖ ≤ Real.exp (-pitch M i)) →
      ∃ e : ∀ i, ComplexDigits (outer M R i) (Tips d) ≃+ ComplexDigits (outer M R i) (Tips d),
        (∀ i, (e i).toEquiv = (g i) ^ n i) ∧
        hedge R x (fun i => Function.update (v i) j (w i)) =
          relabel (fun i => (e i).toEquiv)
            (hedge R x (fun i => Function.update (v i) j (w' i))) := by
  refine ⟨fun i => ComplexDigits.iDual _ (gust j 1), ?_⟩
  intro v L hv w w' n hw hw' hs
  let e (i : ι) : ComplexDigits (outer M R i) (Tips d) ≃+ ComplexDigits (outer M R i) (Tips d) := {
    toEquiv := ComplexDigits.iDual _ (gust j (n i))
    map_add' := (ComplexDigits.iAct _ ((gust j (n i))⁻¹.val)ᵀ).map_add
  }
  refine ⟨e, fun i => ?_, ?_⟩
  · dsimp only [e]
    rw [← map_zpow]
    congr 1
    simpa only [Int.cast_id] using! webGL_axis_zpow (R := ℤ) j (n i)
  have step {w w' : ι → ℂ} {p : ι → ℤ}
      (a : ∀ i, ‖w i‖ ≤ L) (b : ∀ i, ‖w' i‖ ≤ L)
      (s : ∀ i, ‖w i - w' i - p i / pitch M i‖ ≤ Real.exp (-pitch M i)) :=
    wind_map hR hx hx' hq (small_update M j hv a) (small_update M j hv b) j p (noise M s)
      (by rw [update_diff, ← Pi.single_add, add_sub_cancel])
  apply le_antisymm
  · apply (le_relabel (.addEquiv _)).mpr
    refine (step (p := -n) hw' hw ?_).congr ?_
    · intro i
      rw [Pi.neg_apply, Int.cast_neg, neg_div, ← neg_sub (w i) (w' i),
        neg_sub_neg, ← neg_sub, norm_neg]
      exact hs i
    · intro i
      rw [Pi.neg_apply, ← gust_inv, map_inv, inv_inv]
      exact fun _ => rfl
  · exact (relabel_le (.addEquiv _)).mpr (step hw hw' hs)

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder
