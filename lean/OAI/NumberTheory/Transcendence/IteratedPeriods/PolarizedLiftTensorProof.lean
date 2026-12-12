module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedOrbitGrowth
public import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeSplittingFrames
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Slide
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart

/-! Polarized nilpotent lifts are closed under tensor product. -/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open MumfordTate.Spec MumfordTate.H Matrix Filter Topology Groups Module
open scoped unitInterval

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable {ι : Type} {x : ι → ℂ} {B : PuncturedLineFamily x}


/-! ## HasHodgeDegrees -/

variable {hod : HT → GL m ℂ} {wt d : m → ℕ} {g : GL m ℂ}

@[expose]
def HasHodgeDegrees (hod : HT → GL m ℂ) (wt d : m → ℕ) : Prop :=
  ∃ g, IsHodgeSplitting hod wt d g

private lemma hasHodgeDegrees_of_splittings {H : HT → GL m ℂ} {e : m → ℕ} {k : GL m ℂ}
    (s : IsHodgeSplitting hod wt e g) (t : IsHodgeSplitting H wt e k)
    (l : HasHodgeDegrees hod wt d) : HasHodgeDegrees H wt d := by
  obtain ⟨f,u⟩ := l
  refine ⟨k * g⁻¹ * f, IsHodgeSplitting.iff_action.mpr fun z => ?_⟩
  rw [Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, t.action,
    mul_assoc _ _ (g⁻¹).val, ← s.action_inv, ← mul_assoc, mul_assoc _ _ f.val,
    u.action, ← mul_assoc]

variable {J : Type*} {L : Filter J}

lemma HasHodgeDegrees.eventually_exists_splitting {H : J → HT → GL m ℂ}
    (a : IsWeightAdapted hod wt) (l : HasHodgeDegrees hod wt d)
    (h : Tendsto H L (𝓝 hod)) (a' : ∀ᶠ j in L, IsWeightAdapted (H j) wt) :
    ∃ f : J → GL m ℂ, (∃ g, Tendsto f L (𝓝 g)) ∧
      ∀ᶠ j in L, IsHodgeSplitting (H j) wt d (f j) := by
  obtain ⟨g,s⟩ := l
  obtain ⟨V,F,hV,c,_,sp⟩ := s.continue a
  exact ⟨F ∘ H, ⟨_, (c.continuousAt hV).tendsto.comp h⟩,
    (a'.and (h.eventually hV)).mono fun _ e => sp _ e.2 e.1⟩


lemma hasHodgeDegrees_iff_of_preconnectedSpace [TopologicalSpace J] [PreconnectedSpace J] {H : J → HT → GL m ℂ}
    (c : Continuous H) (a : ∀ j, IsWeightAdapted (H j) wt) (j k : J) :
    HasHodgeDegrees (H j) wt d ↔ HasHodgeDegrees (H k) wt d := by
  have l : IsLocallyConstant (fun j => HasHodgeDegrees (H j) wt d) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    obtain ⟨e,g,f,s,_,sp⟩ := (a z).split_tendsto (.of_forall a) (c.tendsto z)
    exact sp.mono fun _ t => propext ⟨hasHodgeDegrees_of_splittings t s, hasHodgeDegrees_of_splittings s t⟩
  exact Iff.of_eq (l.apply_eq_of_preconnectedSpace j k)

lemma PuncturedLineVariation.exists_pathwise_hodgeDegrees (W : PuncturedLineVariation B m) :
    ∃ d, ∀ p, B.IsBasedPath x p → HasHodgeDegrees (W.hod x p) W.wt d := by
  have h0 : B.IsBasedPath x 0 := ⟨rfl, fun _ => .zero B.center⟩
  obtain ⟨d,g,s⟩ := (W.adapted x _ h0).split
  refine ⟨d, fun p hp => ?_⟩
  let curve : C(I, C(I, ℂ)) := ContinuousMap.curry
    ⟨fun z => p (z.1 * z.2), by fun_prop⟩
  have mem u : B.IsBasedPath x (curve u) :=
    ⟨by change p (u*0) = 0; rw [mul_zero, hp.1], fun t => hp.2 (u*t)⟩
  have c : Continuous (fun u => W.hod x (curve u)) :=
    W.continuous_hod.comp_continuous (continuous_const.prodMk curve.continuous) mem

  have z : curve 0 = 0 := by
    apply ContinuousMap.ext; intro t; change p (0*t) = 0; rw [zero_mul, hp.1]
  have o : curve 1 = p := by
    apply ContinuousMap.ext; intro t; change p (1*t) = p t; rw [one_mul]
  rw [← o, hasHodgeDegrees_iff_of_preconnectedSpace c (fun u => W.adapted x _ (mem u)) 1 0, z]
  exact ⟨g,s⟩

lemma push_standardFiltration_eq_hodgeF (s : IsHodgeSplitting hod wt d g) :
    push g.val (standardFiltration (fun i => -(d i : ℤ))) = hodgeF hod := by
  ext p v
  obtain ⟨u,rfl⟩ := mat_surj g.isUnit v
  rw [mulVec_mem_push_iff g.isUnit, s.mem_F, mulVec_mulVec, Units.inv_mul, one_mulVec]
  rfl

private lemma finrank_hodgeF_of_splitting (s : IsHodgeSplitting hod wt d g) (p : ℤ) :
    finrank ℂ (hodgeF hod p) = finrank ℂ (standardFiltration (fun i => -(d i : ℤ)) p) := by
  rw [← push_standardFiltration_eq_hodgeF s]
  exact finrank_glSub _ _


/-! ## Completing tensor stability -/

variable [Fintype ι] {W : PuncturedLineVariation B m} {V : PuncturedLineVariation B n}

omit [DecidableEq m] in
private lemma horizontal_of_slide {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : E → Filtration m} {z : E} (s : View.Slide F z)
    (e : F =ᶠ[𝓝 z] G) (r : ∀ i, ∀ᶠ y in 𝓝 z,
      finrank ℂ (G y i) ≤ finrank ℂ (G z i)) :
    VHS.Horizontal G z := by
  refine VHS.Horizontal.congr ⟨?_, s⟩ e
  intro i
  filter_upwards [e, r i] with y he hr
  rwa [he, e.self_of_nhds]

private lemma horizontal_tensor (f : PolarizedNilpotentLift W) (f' : PolarizedNilpotentLift V)
    (y t) (p : Path (0 : ℂ) t) (hp : B.Valid y p) :
    VHS.Horizontal (fun z : (ι → ℂ) × ℂ =>
      (W.tensor V).hodgeFiltration z.1 (p.trans (.segment t z.2)).toContinuousMap) (y,t) := by
  let q := fun z : (ι → ℂ) × ℂ => p.trans (.segment t z.2)
  have h0 : B.Valid y (q (y,t)) :=
    hp.trans (by change B.Valid y (.segment t t); rw [Path.segment_same]; exact hp.target.valid)
  have c : PathLimit q (𝓝 (y,t)) (q (y,t)) :=
    .trans (.const p) (.segment tendsto_const_nhds (continuous_snd.tendsto _))
  have val := h0.eventually (continuous_fst.tendsto _) c
  have lc := (W.tensor V).hod_limit h0 (continuous_fst.tendsto _) c
  obtain ⟨d,g,b,s,_,sp⟩ := ((W.tensor V).adapted y _ h0.mark).split_tendsto
    (val.mono fun _ hv => (W.tensor V).adapted _ _ hv.mark) lc
  have slide := (View.slide_of_horizontal (f.horiz y t p hp)).bilin
    (View.slide_of_horizontal (f'.horiz y t p hp)) vecTensor
  refine horizontal_of_slide slide (val.mono fun _ hv => (hodgeFiltration_tensor W V hv.mark).symm) ?_
  exact fun i => sp.mono fun _ hs => le_of_eq ((finrank_hodgeF_of_splitting hs i).trans (finrank_hodgeF_of_splitting s i).symm)

private def tensorPolarizedNilpotentLift (f : PolarizedNilpotentLift W) (g : PolarizedNilpotentLift V) : PolarizedNilpotentLift (W.tensor V) where
  d := f.d + g.d
  pos := add_pos f.pos g.pos
  N := kroneckerSum f.N g.N
  Q := tensorPairing f.Q g.Q
  iso y p hp := by
    rw [monodromy_tensor_map]
    exact tensorPairing_isom (f.iso _ _ hp) (g.iso _ _ hp)
  comm y p hp := by
    rw [monodromy_tensor_map]
    exact commute_kroneckerSum (f.comm _ _ hp) (g.comm _ _ hp)
  nil := isNilpotent_kroneckerSum f.nil g.nil
  skew := tensorPairing_skew f.skew g.skew
  lowers y p hp := by
    rw [hodgeFiltration_tensor W V hp]
    exact lowers_tensorFiltration (f.lowers _ _ hp) (g.lowers _ _ hp)
  mw j v := by
    have h := (PuncturedLineFamily.AvoidsPole.zero B.center).valid
    have hc := (PolarizedNilpotentLift.isWeightCoordinateSystem f).tensor (PolarizedNilpotentLift.isWeightCoordinateSystem g) f.nil g.nil
      ((f.polarizedOrbit h).vecTensor_mem_monodromyWeight (g.polarizedOrbit h))
    rw [hc]
    dsimp only [PuncturedLineVariation.tensor]
    simp only [Nat.cast_add, add_sub_add_comm]
  horiz := horizontal_tensor f g
  polarized := by
    obtain ⟨a,ha⟩ := f.polarized
    obtain ⟨b,hb⟩ := g.polarized
    refine ⟨max a b, ?_⟩
    filter_upwards [ha,hb] with y ha hb
    intro p hp r hr hs Y hY
    rw [Nat.cast_add, neg_add, nilpotentOrbitMatrix_kroneckerSum, hodgeFiltration_tensor W V hp, push_tensorFiltration]
    rw [max_mul_of_nonneg _ _ (by positivity), max_le_iff] at hY
    exact tensorPairing_antipodal (ha p hp r hr hs Y hY.1) (hb p hp r hr hs Y hY.2)


theorem PolarizedLiftTensorTheory.holds : PolarizedLiftTensorTheory :=
  ⟨fun f g => ⟨tensorPolarizedNilpotentLift f g,rfl⟩⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods
