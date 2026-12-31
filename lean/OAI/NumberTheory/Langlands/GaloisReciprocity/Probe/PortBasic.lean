module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Port
import OAI.NumberTheory.Langlands.IsLocallyConstant.LCTranslate
import OAI.NumberTheory.Langlands.PadicIndices
import OAI.NumberTheory.Langlands.Nose
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ResonanceShift

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open Langlands

open Langlands.HasTime Langlands.WeilDegree Langlands.LocalWeil

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {S : OpenSubgroup (AbsGal ℚ)} {q : Nat.Primes}

lemma Deg.of_deg {w : WP q} {j : ℕ} (h : deg w = -(j : ℤ)) :
    Deg q j (toGalois _ w) := by
  unfold Deg
  rw [degree_toGalois, ← deg_eq, h]
  simp

lemma Deg.lift {σ} {j} (h : Deg q j σ) :
    ∃ w : WP q, toGalois _ w = σ ∧ deg w = -(j : ℤ) :=
  exists_lift_na _ _ (by simpa using (show (AbsGal.degree _ σ).toAdd = _ from h))

lemma time_of_deg {w : WP q} {j : ℕ} (h : deg w = -(j : ℤ)) :
    time w = -delay q j := by
  rw [time_eq, h, q_eq, delay]
  simp

namespace Port

open MeasureTheory.Langlands

variable (L : Port K q)

lemma continuous_lift (s : Split S q.val) :
    Continuous (fun p : K × (WP q × SU2) => L.lift s p.1 p.2) := by
  apply continuous_induced_rng.mpr
  exact (continuous_fst.mul (L.loc.continuous.comp continuous_snd)).mul continuous_fst.inv

lemma continuous_gal (s : Split S q.val) :
    Continuous (fun p : WP q × K => s.loc (L.place p.2) (toGalois _ p.1)) := by
  simp_rw [← L.gal_lift s _ _ 1]
  have hc : Continuous (fun p : WP q × K => (p.2, p.1, (1 : SU2))) :=
    continuous_snd.prodMk (continuous_fst.prodMk continuous_const)
  have hh := (L.continuous_lift s).comp hc
  have := (galMask.gal K S).continuous.comp hh
  exact this

lemma lc_event (t : Target S q) :
    IsLocallyConstant (fun p : WP q × K => L.event t p.1 p.2) := by
  have hc : IsClopen {p : WP q × K | t.Hit (t.split.loc (L.place p.2) (toGalois _ p.1))} :=
    (show IsClopen (t.U : Set S) from ⟨t.U.isClosed, t.U.isOpen⟩).preimage
      (continuous_const.mul (L.continuous_gal t.split))
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  by_cases h : t.Hit (t.split.loc (L.place p.2) (toGalois _ p.1))
  · filter_upwards [hc.isOpen.mem_nhds h] with x hx
    change t.Hit (t.split.loc (L.place x.2) (toGalois _ x.1)) at hx
    rw [event, ite_eq_left hx, event, ite_eq_left h]
  · filter_upwards [hc.isClosed.isOpen_compl.mem_nhds h] with x hx
    change ¬ t.Hit (t.split.loc (L.place x.2) (toGalois _ x.1)) at hx
    rw [event, ite_eq_right hx, event, ite_eq_right h]

lemma exists_place (α : ClosureHom ℚ ℚ_[q.val]) : ∃ u, L.place u = α := by
  obtain ⟨σ, rfl⟩ := L.α.exists_auto α (Subsingleton.elim ..)
  obtain ⟨u, hu⟩ := GalCompact.gal_surjective K σ⁻¹
  exact ⟨u, by rw [place, hu, inv_inv]⟩

open _root_.MeasureTheory Refract

private lemma double_pos {X Y : Type}
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (f : X × Y → ℝ) (hf : IsLocallyConstant f) (hn : ∀ x y, 0 ≤ f (x,y))
    (x : X) (y : Y) (h : f (x,y) ≠ 0) :
    0 < ∫ x, (∫ y, f (x,y) ∂haarProb _) ∂haarProb _ := by
  have hc : Continuous (fun x => ∫ y, f (x,y) ∂haarProb _) :=
    (hf.curry.comp (fun g => ∫ y, g y ∂haarProb _)).continuous
  have hc' : Continuous (fun y => f (x,y)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hp : 0 < ∫ y, f (x,y) ∂haarProb _ :=
    integral_pos_of_integrable_nonneg_nonzero hc'
      (hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (hn x) h
  exact integral_pos_of_integrable_nonneg_nonzero (x := x) hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x' => integral_nonneg (hn x')) hp.ne'

theorem gain_pos [MeasurableSpace K] [BorelSpace K] (t : Target S q) :
    0 < L.gain t := by
  apply mul_pos (SU2.ratio_pos ..)
  obtain ⟨u, hu⟩ := L.exists_place t.α
  obtain ⟨w, hw, hd⟩ := t.deg.lift
  let i : inertia (WP q) := ⟨w / ((frob _)⁻¹ ^ t.n),
    show deg (w / ((frob _)⁻¹ ^ t.n)) = 0 by simp [hd]⟩
  have hi : scan t.n i = w := div_mul_cancel ..
  have hn (w) (g) : 0 ≤ L.event t w g := by unfold event; split <;> simp
  have hc : Continuous (fun p : inertia (WP q) × K => (scan t.n p.1, p.2)) :=
    ((continuous_scan t.n).comp continuous_fst).prodMk continuous_snd
  have h' := (L.lc_event t).comp_continuous hc
  refine double_pos _ h' (fun i => hn (scan t.n i)) i u ?_
  change L.event t (scan t.n i) u ≠ 0
  rw [hi]
  have hh : t.Hit (t.split.loc (L.place u) (toGalois _ w)) := by
    rw [Target.Hit, Target.σ, hu, hw, inv_mul_cancel]; exact t.U.one_mem
  rw [event, ite_eq_left hh]; exact one_ne_zero

end Port

private lemma exists_iota (q : Nat.Primes) :
    ∃ i : AbsGal.inertia ℚ_[q.val] →ₜ* WP q, ∀ x, toGalois _ (i x) = x := by
  let f : inertia (WP q) →ₜ* AbsGal.inertia ℚ_[q.val] :=
    ((toGalois _).comp (inertia _).subtypeₜ).codRestrict _ fun x =>
      (LocalWeil.mem_inertia _).mp x.prop
  have hf : Function.Bijective f := by
    refine ⟨fun x y e => Subtype.ext (injective_toGalois _ (congrArg Subtype.val e)), ?_⟩
    rintro ⟨σ, hσ⟩
    obtain ⟨w, rfl, -⟩ := exists_lift_na σ 0 (by simp [(AbsGal.mem_inertia _ _).mp hσ])
    exact ⟨⟨w, (LocalWeil.mem_inertia w).mpr hσ⟩, rfl⟩
  let e := MulEquiv.ofBijective f hf
  have hc : Continuous e.toEquiv := f.continuous
  let g : AbsGal.inertia ℚ_[q.val] →ₜ* inertia (WP q) :=
    ⟨e.symm.toMonoidHom, hc.continuous_symm_of_equiv_compact_to_t2⟩
  exact ⟨(inertia _).subtypeₜ.comp g, fun x =>
    congrArg Subtype.val (e.apply_symm_apply x)⟩

namespace ProbeData
open Langlands.UpperRam
variable [MeasurableSpace K] [BorelSpace K]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {d : ProbeData ι S}

/-- Threshold after spectral blocks, before modulation. -/
lemma Basic.port_shift (hd : d.Basic) (P : d.I ⊕ d.J → Param (galMask K S))
    (L : Port K q) :
    ∃ N : ℕ, ∀ c ≥ N, ∀ m : Modulation S, m.Basic → d.Resonant m q c →
      d.Centered P m ∧
        ∃ w ∈ ram ((c : ℝ)-1), ∃ z ≠ 2, Cosine (d.theta P m ∘ L.loc) (w, 1) z := by
  obtain ⟨i, hi⟩ := exists_iota q
  let f := L.loc.comp ((ContinuousMonoidHom.inl ..).comp i)
  have hf g : GalCompact.gal K (f g) = L.α.galMap g := by
    change GalCompact.gal K (L.loc (i g, 1)) = _
    rw [L.gal, hi]
  obtain ⟨N, h⟩ := hd.resonance_shift P q L.α f hf
  refine ⟨N, fun c hc m hm hr => ?_⟩
  obtain ⟨hc, a, ha, z, hz, he⟩ := h c hc m hm hr
  refine ⟨hc, i a, ?_, z, hz, he.comp L.loc.toMonoidHom⟩
  rw [mem_ram, hi]; exact ha

end ProbeData
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
