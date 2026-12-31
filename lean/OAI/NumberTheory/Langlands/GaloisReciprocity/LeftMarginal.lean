module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps

/-!
# Left marginal formula

Contact is integrated against the side densities. For each point of
the first profile, marginal cost per unit of its side mass equals
log p / p^j times the average density of the second at the displaced
points. Thus pointwise bounds on the marginal suffice to control total
contacts including differences. These bounds can be for pools or
weighted sums.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.LeftMarginal

open MeasureTheory.Langlands

open TimeGroup _root_.MeasureTheory Real Filter

variable {K : Sky} (s : Side)

section
variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    (f : Profile G) (z : TimeGroup G)

/-- Side density with respect to Haar. -/
def dens : ℝ :=
  match s with
  | .low => f z
  | .high => scale z * f z

theorem nn : 0 ≤ dens s f z := by
  cases s
  · exact f.nonneg z
  · exact mul_nonneg (scale_pos _).le (f.nonneg z)

theorem zero : dens s f z = 0 ↔ f z = 0 := by
  cases s
  · rfl
  · exact mul_eq_zero_iff_left (scale_pos _).ne'

theorem mono {f g : Profile G} (h : f z ≤ g z) : dens s f z ≤ dens s g z := by
  cases s
  · exact h
  · exact mul_le_mul_of_nonneg_left h (scale_pos _).le

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

theorem mass : s.mass f = ∫ x, dens s f x ∂kappa G := by cases s <;> rfl

theorem integrable : Integrable (dens s f) (kappa G) := by
  cases s
  · exact f.integrable
  · exact (f.isSignal.continuous_mul continuous_scale).integrable

end

variable (d : Shot) (f g : Profile K.G)

/-- Marginal cost. -/
def ratio (z : K.Z) : ℝ :=
  log d.p.val / (d.p.val : ℝ)^d.j *
    ∫ k, dens d.start.flip g (z * d.jump K k) ∂haarProb K.G

theorem ratio_const {c : ℝ} {z : K.Z} (h : ∀ k, dens d.start.flip g (z * d.jump K k) = c) :
    ratio d g z = log d.p.val / (d.p.val : ℝ)^d.j * c := by simp [ratio, h]

private theorem formula (z : K.Z) :
    dens d.start f z * ratio d g z =
      d.factor * (scale z * f z * ∫ k, g (z * d.jump K k) ∂haarProb K.G) := by
  rcases d with ⟨p,j,_|_⟩
  · simp only [ratio, Side.flip_low, dens, Shot.jump, Shot.factor, scale_mul,
      Sky.scale_disp, integral_const_mul]
    have hp : (p.val : ℝ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)
    field_simp
  · exact mul_left_comm ..

theorem contact :
    d.contact K f g = ∫ z, dens d.start f z * ratio d g z ∂K.κ := by
  simp_rw [formula, integral_const_mul]
  exact d.contact_eq K f g

theorem integrable_ratio :
    Integrable (fun z => dens d.start f z * ratio d g z) K.κ := by
  simp_rw [formula]
  exact (d.integrable_contact K f g).const_mul _

theorem witness (h : d.contact K f g ≠ 0) :
    ∃ (z : K.Z) (k : K.G), f z ≠ 0 ∧ g (z * d.jump K k) ≠ 0 := by
  by_contra! hp
  exact h (by simpa using d.contact_eq_const (.of_forall fun z hz k => hp z k hz))

variable {ι : Type*} {s f g} {f' : Profile K.G}
  {t : Finset ι} {D : ι → Shot} {w : ι → ℝ} {c : ℝ}

private theorem sum_int (w : ι → ℝ) (hD : ∀ i ∈ t, (D i).start = s)
    (f g : Profile K.G) :
    let I := fun z => dens s f z * ∑ i ∈ t, w i * ratio (D i) g z
    Integrable I K.κ ∧ ∑ i ∈ t, w i * (D i).contact K f g = ∫ z, I z ∂K.κ := by
  dsimp only
  simp_rw [Finset.mul_sum, mul_left_comm (dens s f _) (w _)]
  have h (i) (hi : i ∈ t) :
      Integrable (fun z => w i * (dens s f z * ratio (D i) g z)) K.κ := by
    rw [← hD i hi]
    exact (integrable_ratio _ _ _).const_mul _
  refine ⟨integrable_finsetSum _ h, ?_⟩
  rw [integral_finsetSum _ h]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [contact, integral_const_mul, hD i hi]

theorem weighted_upper (hD : ∀ i ∈ t, (D i).start = s)
    (h : ∀ᵐ z ∂K.κ, f z ≠ 0 → ∑ i ∈ t, w i * ratio (D i) g z ≤ c) :
    ∑ i ∈ t, w i * (D i).contact K f g ≤ s.mass f * c := by
  rw [(sum_int w hD f g).2, mass, ← integral_mul_const]
  refine integral_mono_ae (sum_int w hD f g).1 ((integrable s f).mul_const c) ?_
  filter_upwards [h] with z hz
  by_cases hf : f z = 0
  · simp [(zero s f z).mpr hf]
  · exact mul_le_mul_of_nonneg_left (hz hf) (nn ..)

theorem weighted_lower (hD : ∀ i ∈ t, (D i).start = s)
    (h : ∀ᵐ z ∂K.κ, f z ≠ 0 → c ≤ ∑ i ∈ t, w i * ratio (D i) g z) :
    s.mass f * c ≤ ∑ i ∈ t, w i * (D i).contact K f g := by
  have h' : ∀ᵐ z ∂K.κ, f z ≠ 0 → ∑ i ∈ t, -w i * ratio (D i) g z ≤ -c := by simpa
  simpa using weighted_upper (w := fun i => -w i) hD h'

theorem weighted {ε : ℝ} (hD : ∀ i ∈ t, (D i).start = s)
    (h : ∀ᵐ z ∂K.κ, f z ≠ 0 → |(∑ i ∈ t, w i * ratio (D i) g z) - c| ≤ ε) :
    |(∑ i ∈ t, w i * (D i).contact K f g) - s.mass f * c| ≤ s.mass f * ε := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, ← mul_add]
    exact weighted_upper hD (h.mono fun _ hz hf =>
      sub_le_iff_le_add.mp (le_of_abs_le (hz hf)))
  · rw [sub_le_comm, ← mul_sub]
    exact weighted_lower hD (h.mono fun _ hz hf =>
      sub_le_comm.mp (abs_sub_le_iff.mp (hz hf)).2)

theorem lower (hD : ∀ i ∈ t, (D i).start = s)
    (h : ∀ᵐ z ∂K.κ, f z ≠ 0 → c ≤ ∑ i ∈ t, ratio (D i) g z) :
    s.mass f * c ≤ ∑ i ∈ t, (D i).contact K f g := by
  simpa using weighted_lower (w := fun _ => 1) hD (g := g) (f := f) (c := c) (by simpa)

theorem bound_one
    (h : ∀ᵐ z ∂K.κ, f z ≠ 0 → ratio d g z ≤ c) :
    d.contact K f g ≤ d.start.mass f * c := by
  simpa using weighted_upper (t := {d}) (D := id) (w := fun _ => 1)
    (s := d.start) (by simp) (g := g) (f := f) (c := c) (by simpa)

theorem diff_le (hD : ∀ i ∈ t, (D i).start = s)
    (hf : f'.toFun ≤ᵐ[K.κ] f.toFun)
    (h : ∀ᵐ z ∂K.κ, f z ≠ 0 → ∑ i ∈ t, ratio (D i) g z ≤ c) :
    ∑ i ∈ t, ((D i).contact K f g - (D i).contact K f' g) ≤
      (s.mass f - s.mass f') * c := by
  have sum (u : Profile K.G) := sum_int (fun _ => 1) hD u g
  simp only [one_mul] at sum
  rw [Finset.sum_sub_distrib, (sum f).2, (sum f').2,
    ← integral_sub (sum f).1 (sum f').1,
    mass, mass, ← integral_sub (integrable ..) (integrable ..), ← integral_mul_const]
  refine integral_mono_ae ((sum f).1.sub (sum f').1)
    (((integrable s f).sub (integrable s f')).mul_const _) ?_
  filter_upwards [hf,h] with z hf hz
  rw [← sub_mul]
  rcases (mono s z hf).eq_or_lt with e|e
  · simp [e]
  · exact mul_le_mul_of_nonneg_left (hz (mt (zero ..).mpr ((nn ..).trans_lt e).ne'))
      (sub_nonneg.mpr e.le)


section Couple

open Finset

variable {σ : Type*} [Fintype ι] [Fintype σ]

private theorem pick {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hs : 0 < ∑ i, u i) (v : ι → ℝ) :
    ∃ i, u i ≠ 0 ∧ ∑ j, u j * v j ≤ (∑ j, u j) * v i := by
  let a := univ.filter (fun i => u i ≠ 0)
  obtain ⟨i,-,hi⟩ := exists_ne_zero_of_sum_ne_zero hs.ne'
  obtain ⟨j,hj,h⟩ := exists_max_image a v ⟨i,by simpa [a]⟩
  simp_rw [sum_mul]
  refine ⟨j,by simpa [a] using hj,sum_le_sum (fun k _ => ?_)⟩
  by_cases hk : u k = 0
  · simp [hk]
  · exact mul_le_mul_of_nonneg_left (h k (by simpa [a])) (hu k)

private theorem ae_active (X : Shape K) :
    ∀ᵐ z ∂K.κ, dens X.side X.thick z ≠ 0 → 0 < X.mass ∧ X.thick z ≠ 0 := by
  rcases X.mass_nonneg.eq_or_lt with h|h
  · rw [Shape.mass, mass] at h
    filter_upwards [(integral_eq_zero_iff_of_nonneg (nn _ _) (integrable _ _)).mp h.symm]
      with z hz hn
    exact (hn hz).elim
  · exact .of_forall fun z hn => ⟨h, mt (zero ..).mpr hn⟩

/-- A point whose sum of scores of translated cells is at least average. -/
theorem couple {X : Shape K} (hm : 0 < X.mass)
    {Y : ι → Shape K} (hp : X.Partition Y)
    (a : σ → K.Z) (v : σ → ι → ℝ)
    (ha : ∀ j z, dens X.side X.thick (z * a j) = dens X.side X.thick z) :
    ∃ (z : K.Z) (i : σ → ι), X.thick z ≠ 0 ∧
      (∀ j, 0 < (Y (i j)).mass ∧ (Y (i j)).thick (z * a j) ≠ 0) ∧
      ∑ j, ∑ k, (Y k).mass / X.mass * v j k ≤ ∑ j, v j (i j) := by
  let m := ∑ j, ∑ k, (Y k).mass / X.mass * v j k
  let D (z) := dens X.side X.thick z
  let w (j k) (z) := dens (Y k).side (Y k).thick (z * a j)
  let F z := D z * m - ∑ j, ∑ k, w j k z * v j k
  have hi j k : Integrable (fun z => w j k z * v j k) K.κ :=
    (((measurePreserving_mul_right K.κ (a j)).integrable_comp
      (integrable (Y k).side (Y k).thick).aestronglyMeasurable).mpr (integrable ..)).mul_const _
  have hs j : Integrable (fun z => ∑ k, w j k z * v j k) K.κ :=
    integrable_finsetSum _ (fun k _ => hi j k)
  have hs' := integrable_finsetSum univ (fun j _ => hs j)
  have hd := (integrable X.side X.thick).mul_const m
  have hF : Integrable F K.κ := hd.sub hs'
  have h0 : ∫ z, F z ∂K.κ = 0 := by
    rw [integral_sub hd hs', integral_mul_const, ← mass,
      integral_finsetSum _ (fun j _ => hs j), sub_eq_zero]
    unfold m
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, integral_finsetSum _ (fun k _ => hi j k)]
    refine sum_congr rfl fun k _ => ?_
    unfold w
    rw [integral_mul_const, integral_mul_right_eq_self, ← mass, ← mul_assoc]
    congr 1
    exact mul_div_cancel₀ _ hm.ne'
  by_contra! h
  have aep : ∀ᵐ z ∂K.κ, ∀ j,
      ∑ k, w j k z = D z ∧
      ∀ k, w j k z ≠ 0 → 0 < (Y k).mass ∧ (Y k).thick (z * a j) ≠ 0 := by
    refine ae_all_iff.mpr fun j => ?_
    filter_upwards [(measurePreserving_mul_right K.κ (a j)).quasiMeasurePreserving.tendsto_ae.eventually
      (hp.ae.and (ae_all_iff.mpr fun k => ae_active (Y k)))] with z hz
    refine ⟨?_, hz.2⟩
    unfold w D
    rw [← ha j z]
    simp_rw [hp.side]
    cases X.side
    · exact hz.1.symm
    · simp [dens, hz.1, mul_sum]
  have ae : ∀ᵐ z ∂K.κ, 0 ≤ F z ∧ (F z = 0 → D z = 0) := by
    filter_upwards [aep] with z hz
    have wn j k : 0 ≤ w j k z := nn ..
    rcases (show 0 ≤ D z from nn ..).eq_or_lt with e|e
    · have wz j k : w j k z = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun k _ => wn j k)).mp
          ((hz j).1.trans e.symm) k (mem_univ k)
      simp [F,← e,wz]
    · choose i hw hv using fun j => pick (wn j) (by rwa [(hz j).1]) (v j)
      have lt : 0 < F z := by
        have ht : ∑ j, v j (i j) < m :=
          h z i (mt (zero ..).mpr e.ne') (fun j => (hz j).2 _ (hw j))
        apply sub_pos.mpr
        refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left ht e)
        rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        rw [← (hz j).1]
        exact hv j
      exact ⟨lt.le, fun g => (lt.ne' g).elim⟩
  have ae0 := (integral_eq_zero_iff_of_nonneg_ae (ae.mono (fun _ x => x.1)) hF).mp h0
  apply hm.ne'
  rw [Shape.mass, mass, ← show (∫ _ : K.Z, (0:ℝ) ∂K.κ) = 0 by simp]
  exact integral_congr_ae ((ae.and ae0).mono fun _ hz => hz.1.2 hz.2)

end Couple

end OAI.NumberTheory.Langlands.GaloisReciprocity.LeftMarginal
