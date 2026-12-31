module

public import OAI.NumberTheory.Langlands.SpectralConvention.Dictionary
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.RepresentationTheory.Langlands.RegKernel
public import OAI.NumberTheory.Langlands.AutEmbedding
public import OAI.NumberTheory.Langlands.Parametrix
public import OAI.NumberTheory.Langlands.UnipPeriodAPI

/-!
# Regular model and cuspidal subspace
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.RegularProof

open LieTheory.Langlands RepresentationTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL SpectralConvention

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

open HilbRep reg

/-- The maximal-unipotent-radical periods are finite measures supported in
compact sets modulo rational/fiber. -/
@[expose] public def PeriodOK (n : ℕ) (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (a b : ℕ) (h : a + b = n),
    let s := Blocks.bin a b h
    IsFiniteMeasure (s.unipotentDHaar F) ∧
    ∃ t, IsCompact t ∧ ∀ y : s.unipotent (Adele F), ∃ g ∈ t, toAuto y.val = toAuto g

public lemma periodOK (n : ℕ) (F : Type) [Field F] [NumberField F] [HaveUnipotentDHaar F] :
    PeriodOK n F := by
  intro a b h s
  have hp := s.isPeriod_unipotent F
  have := hp.prob
  obtain ⟨K, hK, hk⟩ := hp.reps
  refine ⟨inferInstance, _, hK.image continuous_subtype_val, fun y => ?_⟩
  obtain ⟨_, ⟨γ, rfl⟩, hm⟩ := hk y
  exact ⟨_, Set.mem_image_of_mem _ hm, (toAuto_rat_mul γ.val y.val).symm⟩

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MulAction (MGL n (Adele F)) X] [ContinuousSMul (MGL n (Adele F)) X]
  (p : MGL n (Adele F) → X) (μ : Measure X)
  [SMulInvariantMeasure (MGL n (Adele F)) X μ]
  [IsFiniteMeasure μ]

structure Model : Prop where
  loc : Local μ p (Parametrix.prodMeasure n F)
  loc' : Local μ p (adelHaar n F)
  mp : MeasurePreserving p (autoMeasure n F) μ
  fibers {g h} : p g = p h ↔ toAuto g = toAuto h

variable {p μ} (h : Model p μ)
include h

local notation "R" => reg G μ

lemma realized {f : G → ℂ} : (∃ v : R, Realizes p v f) ↔ IsAutoL2 f := by
  rw [realizes_iff h.loc.quotient h.mp]
  constructor
  · rintro ⟨hc, hf, hm⟩
    exact ⟨hc, fun γ g => hf (h.fibers.mpr (toAuto_rat_mul γ g)),
      fun t g => hf (h.fibers.mpr (toAuto_split_mul t g)), hm⟩
  · intro hf
    refine ⟨hf.continuous, fun x y hxy => ?_, hf.memLp⟩
    obtain ⟨γ, t, rfl⟩ := toAuto_eq.mp (h.fibers.mp hxy)
    rw [mul_assoc, hf.rational, hf.split_inv]

lemma split_reg : (R).Split := by
  intro t
  have he (x : X) : (split n F t)⁻¹ • x = x := by
    obtain ⟨g, rfl⟩ := h.loc.quotient.surjective x
    rw [← h.loc.equiv, ← (split_commute ..).eq]
    exact h.fibers.mpr (toAuto_split_mul _ _)
  refine ContinuousLinearMap.ext fun v => Lp.ext ?_
  exact (coe_ρ v _).trans (Eventually.of_forall fun x => congrArg (fun y => lp v y) (he x))

lemma sob [FiniteDM.{0}] (hv : Parametrix.LevelVolume n F) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧
      ∀ m : ℕ, 0 < m → ∀ v ∈ (R).aLevel m, ∃ f, Realizes p ((R).aVal v) f ∧
        ‖f 1‖ ≤ C * m ^ d * (R).aSemi d v := by
  obtain ⟨r, d, s, C, hs, hC, hd⟩ := Parametrix.decomposeFor hv R
  obtain ⟨B, hB, hb⟩ := realizes_kernel h.loc hs
  refine ⟨d, (r + 1 : ℝ) * B * C ^ 2, by positivity, fun m hm v hv => ?_⟩
  obtain ⟨w, k, he, hk⟩ := hd m hm v hv
  let D := C * m ^ d
  choose f hf hf' using fun i =>
    hb (k i) D (hk i).1 (hk i).2.1 (hk i).2.2.1 (w i)
  refine ⟨∑ i, f i, he.symm ▸ Realizes.sum _ (fun i _ => hf i), ?_⟩
  rw [Finset.sum_apply]
  have hD : 0 ≤ D := by unfold D; positivity
  have hsemi : 0 ≤ (R).aSemi d v := apply_nonneg _ _
  calc
    _ ≤ ∑ _ : Fin r, B * D * (C * (R).aSemi d v) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (hf' i).trans (mul_le_mul_of_nonneg_left (hk i).2.2.2 (by positivity)))
    _ ≤ (r + 1 : ℝ) * (B * D * (C * (R).aSemi d v)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = _ := by unfold D; ring

/-- Building a realization by evaluation at the identity. -/
lemma makeRealization [FiniteDM.{0}] [μ.IsOpenPosMeasure]
    (hv : Parametrix.LevelVolume n F)
    (hl : ∀ v, ∃ m, 0 < m ∧ v ∈ (R).aLevel m) :
    ∃ r : AutoRealization R, ∀ v, Realizes p ((R).aVal v) (r.form v) := by
  obtain ⟨d, C, hC, hb⟩ := sob h hv
  have hex (v) : ∃ f, Realizes p ((R).aVal v) f := by
    obtain ⟨m, hm, hv⟩ := hl v
    obtain ⟨_, hf, -⟩ := hb m hm v hv
    exact ⟨_, hf⟩
  choose f hf using hex
  let L : (R).ASmooth →ₗ[ℂ] ℂ :=
    { toFun v := f v 1
      map_add' v w := by
        have ha := (hf v).add (hf w)
        rw [← map_add] at ha
        exact congrFun ((hf _).eq ha) 1
      map_smul' c v := by
        have ha := (hf v).smul c
        rw [← map_smul] at ha
        exact congrFun ((hf _).eq ha) 1 }
  have he (v g) : L ((R).aρ g v) = f v g := by
    have hr := (hf v).right h.loc.equiv g
    rw [← aVal_aρ] at hr
    exact (congrFun ((hf _).eq hr) 1).trans (by rw [one_mul])
  have lr (γ v) : L ((R).aρ (rat γ) v) = L v := by
    rw [he]
    have hr := ((realized h).mp ⟨_, hf v⟩).rational γ 1
    rwa [mul_one] at hr
  have lb : (R).IsSobolev d C L := by
    intro m hm v hv
    obtain ⟨g, hg, hb'⟩ := hb m hm v hv
    rw [hg.eq (hf _)] at hb'
    exact hb'
  let r : AutoRealization R := ⟨L, lr, d, C, hC, lb⟩
  refine ⟨r, fun v => ?_⟩
  rw [show r.form v = f v from funext (he v)]
  exact hf _

lemma compact (hp : PeriodOK n F) (a b : ℕ) (e : a + b = n) :
    ∃ t, IsCompact t ∧
      ∀ y : (Blocks.bin a b e).unipotent (Adele F), ∃ g ∈ t, p y.val = p g := by
  obtain ⟨t, ht, hs⟩ := (hp a b e).2
  refine ⟨t, ht, fun y => ?_⟩
  obtain ⟨g, hg, he⟩ := hs y
  exact ⟨g, hg, h.fibers.mpr he⟩

omit h

def GivesSpace {H : Type} [Group H] [TopologicalSpace H] {π : HilbRep H} (P : π → Prop) : Prop :=
  ∃ C : Subrep π, ∀ v, v ∈ C.S ↔ P v

lemma gives_forall {H : Type} [Group H] [TopologicalSpace H] {π : HilbRep H}
    {ι : Sort*} {P : π → ι → Prop}
    (hp : ∀ i, GivesSpace (fun v => P v i)) :
    GivesSpace (fun v => ∀ i, P v i) := by
  choose C hc using hp
  let S := ⨅ i, (C i).S
  have he v : v ∈ S ↔ ∀ i, v ∈ (C i).S := Submodule.mem_iInf _
  refine ⟨⟨S, ?_, ?_⟩, fun v => (he v).trans (forall_congr' fun i => hc i v)⟩
  · rw [show (S : Set π) = ⋂ i, ((C i).S : Set π) from Set.ext fun v =>
      (he v).trans Set.mem_iInter.symm]
    exact isClosed_iInter fun _ => (C _).closed
  · intro g v hv
    exact (he _).mpr fun i => (C i).stable g ((he v).mp hv i)

public structure Concrete (p : MGL n (Adele F) → X) (μ : Measure X)
    (D : RegularData n F) (C : Subrep D.rep)
    (E : D.rep ≃ₗᵢ[ℂ] Lp ℂ 2 μ) : Prop where
  act (g v) : E (D.rep.ρ g v) =ᵐ[μ] fun x => E v (g⁻¹ • x)
  fn {f} : IsAutoL2 f → ∃ φ : X → ℂ, Continuous φ ∧ E (D.ofFn f) =ᵐ[μ] φ ∧ f = φ ∘ p
  mem (v f) (hf : Measurable f) (he : E v =ᵐ[μ] f) : v ∈ C.S ↔ CuspidalAE (f ∘ p)
  integ (v : Lp ℂ 2 μ) (f : X → ℂ) (hf : Measurable f) (he : v =ᵐ[μ] f)
    (a b) (e : a + b = n) : ∀ᵐ g ∂adelHaar n F,
      Integrable (fun u : (Blocks.bin a b e).unipotent (Adele F) =>
        f (p (u.val * g))) ((Blocks.bin a b e).unipotentDHaar F)

include h

lemma cusp_space (hp : PeriodOK n F) :
    ∃ C : Subrep R, (∀ v f, Realizes p v f → (v ∈ C.S ↔ IsCuspidal f)) ∧
      ∀ v f, Measurable f → lp v =ᵐ[μ] f → (v ∈ C.S ↔ CuspidalAE (f ∘ p)) := by
  let P (v : R) := ∀ (a b) (e : a + b = n), 0 < a → 0 < b →
    v ∈ vanishing p (adelHaar n F) ((Blocks.bin a b e).unipotentDHaar F) Subtype.val
  have hg : GivesSpace P := by
    refine gives_forall fun a => gives_forall fun b => gives_forall fun e =>
      gives_forall fun _ => gives_forall fun _ => ?_
    have := (hp a b e).1
    exact vanishing_subrep h.loc' _ measurable_subtype_coe (compact h hp ..)
  obtain ⟨C, hC⟩ := hg
  refine ⟨C, fun v f hf => (hC v).trans ?_, fun v f hf he => (hC v).trans ?_⟩
  · refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun e =>
      forall_congr' fun _ => forall_congr' fun _ => ?_
    have := (hp a b e).1
    exact vanishing_iff_pointwise h.loc' _ measurable_subtype_coe (compact h hp ..) hf
  · refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun e =>
      forall_congr' fun _ => forall_congr' fun _ => ?_
    have := (hp a b e).1
    exact vanishing_iff h.loc' _ measurable_subtype_coe (compact h hp ..) hf he

omit h in
@[expose] public def Result (p : MGL n (Adele F) → X) (μ : Measure X) : Prop :=
  (∀ f : MGL n (Adele F) → ℂ, IsAutoL2 f → ∀ g, IsAutoL2 (fun x => f (x*g))) ∧
  ∃ D : RegularData n F,
    (∀ f, IsAutoL2 f → f ≠ 0 → D.ofFn f ≠ 0) ∧
    (∀ f g, IsAutoL2 f → IsAutoL2 g → D.ofFn f = D.ofFn g → f = g) ∧
    (PeriodOK n F → ∃ C, D.IsCuspSpace C ∧ ∃ E, Concrete p μ D C E)

lemma main [FiniteDM.{0}] [μ.IsOpenPosMeasure]
    (hv : Parametrix.LevelVolume n F)
    (hl : ∀ v, ∃ m, 0 < m ∧ v ∈ (R).aLevel m) :
    Result p μ := by
  obtain ⟨r, hr⟩ := makeRealization h hv hl
  obtain ⟨L, hL⟩ := ofFn (μ := μ) h.loc.quotient.surjective
  have hrz {f} (hf : IsAutoL2 f) : Realizes p (L f) f := by
    obtain ⟨v, hv⟩ := (realized h).mpr hf
    exact (hL _ _ hv).symm ▸ hv
  let D : RegularData n F :=
    { rep := R
      unitary := reg.unitary
      split := split_reg h
      r := r
      ofFn := L
      inner hf hg := (hrz hf).inner (hrz hg) h.mp
      ofFn_right hf g := hL _ _ ((hrz hf).right h.loc.equiv g)
      maps_integrals := by
        intro α _ ν _ k b s hk hb hs hbs f hf
        have hc := (hrz hf).conv h.loc.equiv hk hb hs hbs
        exact ⟨(realized h).mp ⟨_, hc⟩, hL _ _ hc⟩
      isAutoL2 v := (realized h).mp ⟨_, hr v⟩
      ofFn_form v := hL _ _ (hr v) }
  refine ⟨fun _ hf g => (realized h).mp ⟨_, (hrz hf).right h.loc.equiv g⟩, D, ?_, ?_, ?_⟩
  · intro f hf hne he
    change L f = 0 at he
    exact hne ((hrz hf).eq (he.symm ▸ Realizes.zero))
  · intro f g hf hg he
    change L f = L g at he
    exact (hrz hf).eq (he.symm ▸ hrz hg)
  · intro hp
    obtain ⟨C, hC, he⟩ := cusp_space h hp
    refine ⟨C, ⟨fun hf => (hC _ _ (hrz hf)).mpr,
      fun {v} => (hC _ _ (hr v)).mp⟩, .refl .., ?_⟩
    refine ⟨fun g v => coe_ρ v g, fun hf => hrz hf, he, ?_⟩
    intro v f hf he a b e
    have := (hp a b e).1
    exact period_integrable h.loc' _ measurable_subtype_coe (compact h hp ..) hf he

omit h

public theorem prove [NeZero n] [FiniteDM.{0}] [IsFiniteMeasure (autoMeasure n F)]
    (hv : Parametrix.LevelVolume n F)
    (hl : ∀ (π : HilbRep G) v, ∃ m, 0 < m ∧ v ∈ π.aLevel m) :
    Result toAuto (spaceMeasure n F) := by
  refine main (p := toAuto) (μ := spaceMeasure n F) ?_ hv (hl _)
  suffices h : ∀ dg : Measure G, [dg.IsHaarMeasure] → Local (spaceMeasure n F) toAuto dg from
    ⟨h _, h _, measurePreserving_toAuto, Iff.rfl⟩
  intro dg h
  refine Local.of_bound isOpenQuotientMap_toAuto.isQuotientMap toAuto_mul ?_
  intro s hs
  obtain ⟨C, hC, hb⟩ := autoMeasure_compact_bound dg hs
  refine ⟨C, hC, fun f hf => ?_⟩
  rw [spaceMeasure, lintegral_map hf measurable_toAuto]
  exact hb _ (hf.comp measurable_toAuto)
    (fun _ _ => congrArg f (toAuto_rat_mul _ _))
    (fun _ _ => congrArg f (toAuto_split_mul _ _))

end OAI.NumberTheory.Langlands.RegularProof
