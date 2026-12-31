module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Tray
public import OAI.NumberTheory.Langlands.Plaque.Geo.GeoTransversal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Large stable plaques under prescribed height -/

noncomputable section

open Set Topology Filter MeasureTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drift
open FieldSetup Wall Plaque MGL

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {B : Shape (l.roster Unit)}

@[expose] public def Sticky (y : B.Coast) (T) :=
  letI := l.action; l.geometry.Stable (stab y) T

variable [HaveLocale]

lemma along_roof (laws : S.RoofLaws) {K} (hK : IsCompact K)
    {W : Set l.Window} (hW : IsCompact W) :
    ∃ K', IsCompact K' ∧ ∃ C ≥ (1 : ℝ), ∀ H x, x ∈ S.roof K H →
      ∀ w ∈ W, l.view x w ∈ S.roof K' (C * H) := by
  let away (v : l.geometry.V) :=
    (v : awayK S.n F p S.b).val
  let vec (w : l.Window) :=
    (away w.2.2)⁻¹ * ((insertPrime (l.localize w.2.1))⁻¹ * (Offset.adel w.1)⁻¹)
  have c : Continuous vec :=
    ((show Continuous away from continuous_subtype_val).comp continuous_snd.snd).inv.mul
      ((continuous_insertPrime.comp (l.localize_homeo.continuous.comp continuous_snd.fst)).inv.mul
        (Offset.continuous_adel.comp continuous_fst).inv)
  obtain ⟨K',h,C,hC,m⟩ := laws.move hK (hW.image c)
  refine ⟨_,h,C,hC,fun H x hx w hw => ?_⟩
  have b := m H x hx _ ⟨w,hw,rfl⟩
  unfold vec at b
  rw [mul_smul,mul_smul] at b
  exact b

lemma spread (laws : S.RoofLaws) {K} (hK : IsCompact K) (y : B.Coast) :
    ∃ K', IsCompact K' ∧ ∃ C ≥ (1 : ℝ), ∀ H, ∃ T,
      Sticky y T ∧ S.roof K H ⊆ T ∧ T ⊆ S.roof K' (C * H) := by
  let := l.action; have ok := l.geometry_OK; let := ok.compact
  obtain ⟨V,cV,nV⟩ := exists_compact_mem_nhds (1 : Offset S.n F)
  choose m sub _ cover using fun x => ok.nhds_reads (stab_isCO y) x nV
  obtain ⟨K',k,C,hC,b⟩ := along_roof (l := l) laws hK
    (cV.prod ((stab_isCO y).isCompact.prod isCompact_univ))
  refine ⟨K',k,C,hC,fun H => ?_⟩
  let T x := (⟨x,m x⟩ : l.geometry.Foot).tube (stab y)
  obtain ⟨A,a,t⟩ := (laws.compact hK H).elim_nhds_subcover T (fun x _ => cover x)
  refine ⟨A.sup T,Geo.Stable.sup _ (fun _ _ => ok.stable_tube (stab_isCO y) _),?_,?_⟩
  · rintro x hx
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (t hx)
    exact (Finset.le_sup (f := T) hj) hx
  · refine Finset.sup_le fun x hx => ?_
    rintro _ ⟨w,⟨hw,h⟩,rfl⟩
    exact b H x (a x hx) w ⟨sub x (subset_closure hw),h⟩

omit [HaveLocale] in
lemma shave {d C D : ℝ} (hd : 0 < d) (hD : 0 < D) :
    ∀ᶠ H in atTop, C * (H / D) ^ (-d) ≤ H ^ (-(d / 2)) / 2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < d / 2)).eventually
      (eventually_ge_atTop (2*C/D^(-d)))] with H h b
  rw [Real.div_rpow h.le hD.le, show -(d/2) = d/2 + -d by ring, Real.rpow_add h]
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 2), ← mul_assoc, ← mul_div_assoc,
    mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right b (by positivity)

@[expose] public def Canopy (l : S.Scope p) (δ : ℝ) : Prop :=
  ∀ (B : Shape (l.roster Unit)) (y : B.Coast),
    ∃ K, IsCompact K ∧ ∀ᶠ H in atTop, ∃ T, Sticky y T ∧
      T ⊆ S.roof K H ∧ l.geometry.μ.real Tᶜ ≤ H ^ (-δ) / 2

public lemma canopy (l : S.Scope p) (laws : S.RoofLaws) :
    ∃ δ > 0, Canopy l δ := by
  let := l.action; let := l.geometry_OK.prob
  obtain ⟨K,k,d,hd,C,_,tail⟩ := laws.tail
  refine ⟨d/2,by positivity,fun B y => ?_⟩
  obtain ⟨K',k',D,hD,t⟩ := spread laws k y
  have pos : 0 < D := by positivity
  refine ⟨K',k',?_⟩
  filter_upwards [eventually_ge_atTop D,shave (C := C) hd pos] with H h b
  obtain ⟨T,w,s,b'⟩ := t (H / D)
  rw [mul_div_cancel₀ _ pos.ne'] at b'
  exact ⟨T,w,b',(measureReal_mono (compl_subset_compl.mpr s)).trans
    ((tail _ ((one_le_div pos).mpr h)).trans b)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Drift
