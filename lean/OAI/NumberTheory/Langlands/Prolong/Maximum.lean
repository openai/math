module

public import OAI.NumberTheory.Langlands.Genuine
public import OAI.NumberTheory.Langlands.FullFiniteContact.FiniteContact
import OAI.NumberTheory.Langlands.FinPlace.Residue
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Finite local presentation: intrinsic identification of the subgroup by peak density

Supplement for comparing Lean choices and construction in P2,
a posteriori using P6 genuineness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Prolong

open MeasureTheory.Langlands

open _root_.Topology _root_.MeasureTheory WeilDegree

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {v : FinPlace F}
  (P : Prolong K ι v)

def zeroGroup : Subgroup (ZF K ι) :=
  P.D.toSubgroup ⊓ (MonoidHom.fst _ _).ker

instance : CompactSpace P.zeroGroup := by
  apply isCompact_iff_compactSpace.mp
  let S : Set (ZF K ι) := {1} ×ˢ Set.univ
  have : (P.zeroGroup : Set (ZF K ι)) = (P.D : Set (ZF K ι)) ∩ S := by
    ext z
    change (_ ∧ z.1 = 1) ↔ _ ∧ z.1 = 1 ∧ z.2 ∈ Set.univ
    simp only [Set.mem_univ, and_true]; rfl
  rw [this]
  exact (isCompact_singleton.prod isCompact_univ).inter_left P.D.isClosed'

def sliceSet : Set (ZF K ι) :=
  {z | z ∈ P.D ∧ z.1.toAdd = Real.log v.q}

open scoped ENNReal

def peakGroup (x : ZF K ι) (δ : P.zeroGroup → ℝ≥0∞) : Subgroup (ZF K ι) :=
  Subgroup.closure ((fun t : P.zeroGroup => x * t) '' {t | ∀ s, δ s ≤ δ t})

section
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Continuous density on the first positive time slice, using an origin x therein. -/
def IsDensity (x : ZF K ι) (δ : P.zeroGroup → ℝ≥0∞) : Prop :=
  Continuous δ ∧
  P.fieldContact.restrict {z | z.1.toAdd = Real.log v.q} =
    ((haarProb _).withDensity δ).map fun t : P.zeroGroup => x * t

variable {P} {x : ZF K ι} {δ ε : P.zeroGroup → ℝ≥0∞}

lemma IsDensity.unique (h : P.IsDensity x δ) (g : P.IsDensity x ε) : δ = ε := by
  have em : MeasurableEmbedding (fun t : P.zeroGroup => x * t) := by
    apply IsClosedEmbedding.measurableEmbedding
    exact (continuous_const.mul continuous_subtype_val).isClosedEmbedding
      ((mul_right_injective x).comp Subtype.val_injective)
  exact Measure.eq_of_ae_eq
    ((withDensity_eq_iff_of_sigmaFinite h.1.measurable.aemeasurable
      g.1.measurable.aemeasurable).mp (em.map_injective (h.2.symm.trans g.2))) h.1 g.1

private lemma weight_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : Y → ℝ≥0∞}
    {g : X → Y} (hf : Measurable f) (hg : Measurable g) (μ : Measure X) :
    (μ.map g).withDensity f = (μ.withDensity (f ∘ g)).map g := by
  ext s hs
  rw [Measure.map_apply hg hs, withDensity_apply _ hs, setLIntegral_map hs hf hg,
    withDensity_apply _ (hg hs)]
  rfl

lemma IsDensity.move (h : P.IsDensity x δ) (y : P.zeroGroup) :
    P.IsDensity (x * y) (δ ∘ (y * ·)) :=
  ⟨h.1.comp (continuous_const.mul continuous_id), by
    rw [h.2]
    nth_rw 1 [← map_mul_left_eq_self (haarProb _) y]
    rw [weight_map h.1.measurable (measurable_const_mul y),
        Measure.map_map (by fun_prop) (measurable_const_mul y)]
    simp [Function.comp_def, mul_assoc]⟩

end

lemma peakGroup_move (x : ZF K ι) (δ : P.zeroGroup → ℝ≥0∞) (y : P.zeroGroup) :
    P.peakGroup (x * y) (δ ∘ (y * ·)) = P.peakGroup x δ := by
  unfold peakGroup
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨t, h, rfl⟩
    refine ⟨y * t, fun s => ?_, (mul_assoc x y t).symm⟩
    simpa using (show δ (y * (y⁻¹ * s)) ≤ δ (y * t) from h _)
  · rintro _ ⟨t, h, rfl⟩
    refine ⟨y⁻¹ * t, fun s => ?_, by simp [mul_assoc]⟩
    simpa using h (y * s)

section
variable {L : ℝ}

private def weight (L : ℝ) (u : SU2) : ℝ≥0∞ :=
  .ofReal (SU2.poisson (Real.exp (-L / 2)) u)

private lemma pos_den (h : 0 < L) (u : SU2) :
    0 < 1 - 2 * Real.exp (-L / 2) * u.re + Real.exp (-L / 2) ^ 2 := by
  have : Real.exp (-L / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  nlinarith [u.re_le, Real.exp_pos (-L / 2), sq_pos_of_pos (sub_pos.mpr this)]

private lemma cw (h : 0 < L) : Continuous (weight L) := by
  unfold weight SU2.poisson
  refine ENNReal.continuous_ofReal.comp (g := ENNReal.ofReal) (f := fun _ => _) ?_
  exact Continuous.inv₀ (by fun_prop) (fun u => (pos_den h u).ne')

private lemma weight_lt (h : 0 < L) {u : SU2} (hu : u ≠ 1) :
    weight L u < weight L 1 := by
  rw [weight, weight, SU2.poisson, SU2.poisson, ENNReal.ofReal_lt_ofReal_iff
    (inv_pos.mpr (pos_den h 1))]
  simp only [← one_div]
  apply one_div_lt_one_div_of_lt
  · exact pos_den h 1
  · have : u.re < 1 := lt_of_le_of_ne u.re_le (by simpa using hu)
    rw [SU2.re_one]
    nlinarith [Real.exp_pos (-L / 2)]
end

private lemma lp (v : FinPlace F) : 0 < Real.log v.q := Real.log_pos (by exact_mod_cast v.one_lt_q)

variable [FullLocal K]

private def base : ZF K ι := P.locW (frob P.W)

variable [FullLocalBasic K]

private lemma t_eq (wu) :
    (P.locFin wu).1.toAdd = deg wu.1 * Real.log v.q := by
  rw [P.time_locFin, LocalWeil.ntime_apply_na, P.degree_proj, FinPlace.resCard_comp]
  rfl

private lemma base_mem : P.base ∈ P.sliceSet :=
  ⟨P.locFin_mem _, by simp [base, locW_apply, P.t_eq]⟩

private lemma zero_iff (wu) :
    P.locFin wu ∈ P.zeroGroup ↔ deg wu.1 = 0 := by
  change (P.locFin wu ∈ P.D ∧ (P.locFin wu).1.toAdd = 0) ↔ _
  rw [P.t_eq]
  simp [P.locFin_mem, (lp v).ne']

private def push : inertia P.W × SU2 →ₜ* P.zeroGroup where
  toFun wu := ⟨P.locFin (wu.1, wu.2), (P.zero_iff _).mpr wu.1.property⟩
  map_one' := Subtype.ext (map_one P.locFin)
  map_mul' x y := Subtype.ext (map_mul P.locFin (x.1.val, x.2) (y.1.val, y.2))
  continuous_toFun := by fun_prop

private lemma push_onto : Function.Surjective P.push := by
  rintro ⟨z, hz⟩
  obtain ⟨⟨w, u⟩, rfl⟩ := show z ∈ Set.range P.locFin by rw [P.range_locFin]; exact hz.1
  exact ⟨(⟨w, (P.zero_iff _).mp hz⟩, u), rfl⟩

local notation "L" => Real.log v.q

private def r (t : P.zeroGroup) : ℝ≥0∞ :=
  weight L (Function.invFun P.push t).2

private def rho : P.zeroGroup → ℝ≥0∞ :=
  ENNReal.ofReal L • P.r

variable [GenuineLocal K]

private lemma pull (wu) : P.r (P.push wu) = weight L wu.2 := by
  have h : Function.Injective P.push := by
    intro x y h
    have e : (x.1.val, x.2) = (y.1.val, y.2) :=
      P.locFin_injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2
  rw [r, Function.leftInverse_invFun h wu]

private lemma cr : Continuous P.r := by
  apply ((map_continuous P.push).isClosedMap.isQuotientMap
    (map_continuous _) P.push_onto).continuous_iff.mpr
  simpa only [Function.comp_def, pull] using (cw (lp v)).comp
    (continuous_snd (X := inertia P.W))

private lemma peak (wu) : (∀ t, P.rho t ≤ P.rho (P.push wu)) ↔ wu.2 = 1 := by
  rw [P.push_onto.forall]
  simp only [rho, Pi.smul_apply, smul_eq_mul, pull,
    ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (lp v)).ne' ENNReal.ofReal_ne_top]
  constructor
  · intro h
    by_contra e
    exact (weight_lt (lp v) e).not_ge (h 1)
  · intro h x
    rw [h]
    by_cases e : x.2 = 1
    · rw [e]
    · exact (weight_lt (lp v) e).le

private lemma identified :
    P.peakGroup P.base P.rho = P.locW.toMonoidHom.range := by
  apply le_antisymm
  · rw [peakGroup, Subgroup.closure_le]
    rintro _ ⟨t, h, rfl⟩
    obtain ⟨⟨w, u⟩, rfl⟩ := P.push_onto t
    obtain rfl : u = 1 := (P.peak _).mp h
    exact ⟨_, map_mul P.locW (frob P.W) w.val⟩
  · let H := P.peakGroup P.base P.rho
    have g (w : inertia P.W) : P.locW (frob P.W) * P.locW w ∈ H :=
      Subgroup.subset_closure ⟨P.push (w, 1), (P.peak _).mpr rfl, rfl⟩
    have f : P.locW (frob P.W) ∈ H := by simpa using g 1
    have i (w : inertia P.W) : P.locW w ∈ H := by
      simpa using H.mul_mem (H.inv_mem f) (g w)
    rintro _ ⟨w, rfl⟩
    let t := frob P.W ^ deg w
    change P.locW w ∈ H
    rw [← mul_inv_cancel_left t w, map_mul]
    refine H.mul_mem ?_ (i ⟨_, show deg _ = 0 by simp [t]⟩)
    simpa [t] using H.zpow_mem f (deg w)

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

private lemma kernel_eq :
    (kernelSlice P.W 1).map P.locFin =
      ((haarProb _).withDensity P.r).map (fun y : P.zeroGroup => P.base * y) := by
  let τ := fun w : inertia P.W => frob P.W * w
  let T : inertia P.W × SU2 → P.W × SU2 := Prod.map τ id
  have mT : Measurable T := by unfold T τ; fun_prop
  let f : P.W × SU2 → ℝ≥0∞ := fun x => weight L x.2
  have d : (degHaar P.W 1).prod (haarProb SU2) = (haarProb _).map T := by
    have : degHaar P.W 1 = (haarProb _).map τ := by
      rw [degHaar, zpow_one, subHaar_eq, 
        Measure.map_map (measurable_const_mul _) measurable_subtype_coe]
      rfl
    rw [this, haarProb_prod, 
      ← Measure.map_prod_map _ _ (by unfold τ; fun_prop) measurable_id, Measure.map_id]
  have k : kernelSlice P.W 1 = ((haarProb _).withDensity (f ∘ T)).map T := by
    have mf := (cw (lp v)).measurable
    simp only [kernelSlice, regSlice, Nat.cast_one, P.q_eq, 
      one_mul, one_ne_zero, ↓reduceIte, add_zero]
    change (degHaar P.W 1).prod ((haarProb SU2).withDensity (weight L)) = _
    rw [prod_withDensity_right mf, d, weight_map (f := f) (mf.comp measurable_snd) mT]
  have e : f ∘ T = P.r ∘ P.push := funext fun x => (P.pull x).symm
  have mp := (map_continuous P.push).measurable
  rw [k, e, Measure.map_map (map_continuous _).measurable mT,
    ← (haarProb_preserving P.push P.push_onto).map_eq,
    weight_map P.cr.measurable mp, Measure.map_map (by fun_prop) mp]
  congr 1
  funext wu
  simpa using! map_mul P.locFin (frob P.W, 1) (wu.1.val, wu.2)

variable [HasContact K] [FullFiniteContact K]

private lemma is_rho : P.IsDensity P.base P.rho := by
  refine ⟨(ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp P.cr, ?_⟩
  have h := FullFiniteContact.formula P 1
  rw [Nat.cast_one, one_mul] at h
  rw [h, mapOffOne, mapOrZero_eq_map (f := P.locFin) (by fun_prop), kernel_eq,
    Measure.restrict_eq_self_of_ae_mem, rho, withDensity_smul _ P.cr.measurable,
    Measure.map_smul (f := fun y : P.zeroGroup => P.base * y) _ (by fun_prop)]
  apply (ae_map_iff (by fun_prop) (measurableSet_singleton _).compl).mpr
  refine Filter.Eventually.of_forall fun y (e : P.base * y = (1 : ZF K ι)) => ?_
  have z : P.base.1.toAdd + (y : ZF K ι).1.toAdd = 0 :=
    congrArg (fun z => z.1.toAdd) e
  rw [P.base_mem.2, show (y : ZF K ι).1.toAdd = 0 from y.property.2, add_zero] at z
  exact (lp v).ne' z

/-- The W-tilde subgroup is precisely the subgroup generated by the peak set of
the continuous density of contact measure on the first positive time slice.
Density here is with respect to translated time-zero Haar probability; it exists
and is unique, using any point x of the slice for translation. -/
theorem maximum_set :
    P.sliceSet.Nonempty ∧ ∀ x ∈ P.sliceSet, (∃! δ, P.IsDensity x δ) ∧
      ∀ δ, P.IsDensity x δ → (∀ t, δ t ≠ ∞) ∧ P.peakGroup x δ = P.locW.toMonoidHom.range := by
  refine ⟨⟨P.base, P.base_mem⟩, fun x hx => ?_⟩
  have hz : P.base⁻¹ * x ∈ P.zeroGroup := by
    refine ⟨P.D.mul_mem (P.D.inv_mem P.base_mem.1) hx.1, ?_⟩
    change -P.base.1.toAdd + x.1.toAdd = 0
    rw [P.base_mem.2, hx.2, neg_add_cancel]
  let y : P.zeroGroup := ⟨_, hz⟩
  rw [show x = P.base * y from (mul_inv_cancel_left _ _).symm]
  have h := P.is_rho.move y
  refine ⟨⟨_, h, fun _ g => g.unique h⟩, fun δ hδ => ?_⟩
  rw [hδ.unique h, peakGroup_move, identified]
  exact ⟨fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, rfl⟩

end OAI.NumberTheory.Langlands.Prolong
