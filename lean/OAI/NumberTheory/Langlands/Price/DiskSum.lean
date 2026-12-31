module

public import OAI.NumberTheory.Langlands.Price.SumPrice
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
public import OAI.NumberTheory.Langlands.Price.HoloOn.HoloDef
import OAI.NumberTheory.Langlands.Price.Schwarz
import OAI.NumberTheory.Langlands.Price.Chart
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.PhaseCore
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.Price.Regular

/-!
# A disk principle for gluing prices
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Set Filter Topology

variable {ι : Type} [Fintype ι] {C : TriCat.{0}} {D : ι → TriCat.{0}}
  {P P' : Price C} {Q Q' : ∀ i, Price (D i)} {F : ∀ i, C ⥤ D i}

open MeasureTheory in
/-- A criterion for a pointwise sum price: total vertex mass is no greater
than the proposed sum-price mass, and bounds roughly match. -/
public lemma sumPrice_of_mass (ex : ∀ i, TriCat.Exact (F i))
    (z : ∀ X, P.Z X = ∑ i, (Q i).Z ((F i).obj X))
    (sends : ∀ i, P.Sends (Q i) (F i) 1)
    (reg : P.Regular)
    (b : ∀ X, ∑ i, (Q i).mass ((F i).obj X) ≤ P.mass X) :
    P.SumPrice Q F := by
  have r X : (fun p => P.r p X) = (fun p => ∑ i, (Q i).r p ((F i).obj X)) := by
    have le p : P.r p X ≤ ∑ i, (Q i).r p ((F i).obj X) := by
      change turnIm p (P.Z _) ≤ _
      rw [z, ← turnImCLM_apply, map_sum]
      exact Finset.sum_le_sum fun i _ => (sends i).turnIm_le_r le_rfl (ex i) p X
    have q : ∀ i ∈ Finset.univ, Integrable (fun p => (Q i).r p ((F i).obj X)) :=
      fun i _ => (Q i).integrable_r _
    have nn p := sub_nonneg.mpr (le p)
    have e := (integral_eq_zero_iff_of_nonneg nn
      ((integrable_finsetSum _ q).sub (P.integrable_r X))).mp (by
        refine le_antisymm ?_ (integral_nonneg nn)
        rw [integral_sub (integrable_finsetSum _ q) (P.integrable_r X),
          integral_finsetSum _ q, P.integral_r]
        simp_rw [integral_r]
        rw [← Finset.mul_sum, sub_nonpos]
        exact mul_le_mul_of_nonneg_left (b X) (by positivity))
    refine (Continuous.ae_eq_iff_eq volume (P.continuous_r X)
      (continuous_finsetSum _ (fun i _ => (Q i).continuous_r _))).mp ?_
    exact e.mono fun _ hp => (sub_eq_zero.mp hp).symm
  have zero p X : P.r p X = 0 ↔ ∀ i, (Q i).r p ((F i).obj X) = 0 := by
    change (fun q => P.r q X) p = _ ↔ _
    rw [r]
    simpa using Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun i _ => (Q i).r_nonneg p ((F i).obj X))
  have low p X : P.Low p X ↔ ∀ i, (Q i).Low p ((F i).obj X) := by
    simp_rw [low_iff_r, zero]
    exact ⟨fun h i q l => h q l i, fun h q l i => h i q l⟩
  have hi {p X} (x : P.High p X) (i) : (Q i).High p ((F i).obj X) := by
    rw [← sub_zero p]
    refine reg.map_high (K := 1) (ex i) (fun Y => ?_) ?_ x
    · rw [one_mul]
      refine le_trans ?_ (b Y)
      exact Finset.single_le_sum (fun j _ => (Q j).mass_nonneg ((F j).obj Y)) (Finset.mem_univ i)
    · intro u Y y
      rw [sub_zero, ge_iff_r]
      exact fun q l => (zero q Y).mp (P.ge_iff_r.mp y q l) i
  refine ⟨ex, ?_, fun p X => low p X, z⟩
  intro p X
  refine ⟨hi, fun h => ?_⟩
  have t := P.cut p X
  obtain ⟨a,_,y,_⟩ := P.bounded (P.lower p X)
  refine t.high_iff.mpr (P.isZero y ((low a _).mpr fun i => ?_))
  have cut : (Q i).IsCut p ((F i).obj (P.upper p X)) ((F i).obj X) ((F i).obj (P.lower p X)) :=
    ⟨hi t.high i, (low p _).mp t.low i, t.ext.map (ex i)⟩
  exact (Q i).low_zero _ (cut.high_iff.mp (h i))

public lemma SumPrice.disp (h : P.SumPrice Q F) (h' : P'.SumPrice Q' F) {d : ℝ}
    (v : ∀ i, (Q i).Disp (Q' i) d) : P.Disp P' d where
  high _ _ x := h'.high.mpr fun i => (v i).high (h.high.mp x i)
  low _ _ x := h'.low.mpr fun i => (v i).low (h.low.mp x i)

private def combine (F : ∀ i, C ⥤ D i) : (∀ i, D i → ℂ) →ₗ[ℂ] (C → ℂ) where
  toFun W X := ∑ i, W i ((F i).obj X)
  map_add' := by intros; funext; exact Finset.sum_add_distrib
  map_smul' := by intros; funext; simp [Finset.mul_sum]

variable {q : ℂ → ∀ i, Price (D i)} {p : ℂ → Price C} {s : Set ℂ}

/-- HoloOn follows from continuity and vertex HoloOn, for summed charges. -/
private lemma sum_holo (hq : ∀ i, HoloOn (fun z => q z i) s)
    (F : ∀ i, C ⥤ D i)
    (eq : ∀ z ∈ s, (p z).Z = combine F (fun i => (q z i).Z))
    (cp : ContinuousOn p s) : HoloOn p s where
  continuousOn := cp
  differentiableOn X :=
    (DifferentiableOn.fun_sum fun i _ => (hq i).differentiableOn ((F i).obj X)).congr
      (fun z hz => congrFun (eq z hz) X)
  finite z hz := by
    choose V fin e using fun i => (hq i).finite z hz
    refine ⟨_,(Submodule.fg_pi fin).map (combine F),?_⟩
    filter_upwards [eventually_all.mpr e, self_mem_nhdsWithin] with w ew ws
    exact ⟨_, fun i _ => ew i, (eq w ws).symm⟩

private lemma SumPrice.error_diff (h : P.SumPrice Q F)
    {U V : ∀ i, D i → ℂ} {ε : ℝ}
    (e : ∀ i X, ‖U i X - V i X‖ ≤ ε * (Q i).mass X) (X : C) :
    ‖combine F U X - combine F V X‖ ≤ ε * P.mass X := by
  rw [← Pi.sub_apply, ← map_sub, h.mass, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => e i _)

/-- Disk/compact maximum principle for pointwise gluing.
A complete sum-price is needed as a reference; all variations stay small
from its vertices. On the boundary suppose sum-prices exist. Then they
exist throughout. -/
public theorem SumPrice.fill [Deformation]
    (h : P.SumPrice Q F) (cp : P.Complete)
    (hs : IsCompact s) (hq : ∀ i, HoloOn (fun z => q z i) s)
    (c : ∀ z ∈ s, ∀ i, (Q i).Close (q z i) (1/4))
    (bd : ∀ z ∈ frontier s, ∃ P' : Price C, P'.SumPrice (q z) F)
    {z : ℂ} (hz : z ∈ s) :
    ∃ P' : Price C, P'.Complete ∧ P'.SumPrice (q z) F := by
  let W w := combine F fun i => (q w i).Z
  have err w (hw : w ∈ s) : P.Error (W w) (1/3) := by
    intro X
    have eq : P.Z X = combine F (fun i => (Q i).Z) X := h.charge X
    rw [eq]
    exact h.error_diff (fun i => (c w hw i).quarter_error) X
  have chart w (hw : w ∈ s) : P.Chart (W w) := by
    refine ⟨cp,?_,1/3,by norm_num,by norm_num,err w hw⟩
    intro X Y Z t
    change (∑ i, (q w i).Z _) = (∑ i, (q w i).Z _) + (∑ i, (q w i).Z _)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (q w i).add (t.map (h.exact i))
  let r w := P.deform (W w)
  have ch w (hw : w ∈ s) : (r w).Z = W w := (chart w hw).deform_charge
  have qm w (hw : w ∈ s) i X : (q w i).mass X ≤ (4/3) * (Q i).mass X :=
    ((c w hw i).mass X).trans (mul_le_mul_of_nonneg_right quarter_exp ((Q i).mass_nonneg _))
  have hr : HoloOn r s := by
    refine sum_holo hq F ch ?_
    intro x hx
    refine (chart x hx).tendsto ?_ tendsto_const_nhds
      ⟨⟨_, by norm_num, (err x hx).norm_le⟩,?_⟩
    · filter_upwards [self_mem_nhdsWithin] using chart
    intro ε e
    have ev : ∀ᶠ w in 𝓝[s] x, ∀ i, (q x i).Error (q w i).Z (ε * (3/4)) :=
      eventually_all.mpr fun i => ((hq i).continuousOn x hx).eventually
        ((q x i).eventually_error (by positivity))
    filter_upwards [ev] with w ew X
    refine h.error_diff ?_ X
    intro i Y
    exact (ew i Y).trans ((mul_le_mul_of_nonneg_left (qm x hx i Y)
      (by positivity)).trans (by ring_nf; exact le_rfl))
  have g := mass_gauge hr (fun i w => q w i) F hq h.exact (by
    intro w hw
    refine ⟨2,fun X => ?_⟩
    have m := Deformation.mass_lower (by norm_num : (0:ℝ) ≤ 1/3)
      ((chart w hw).disp.mono (by norm_num)) (by rw [(chart w hw).deform_charge]; exact err w hw) X
    refine (Finset.sum_le_sum (fun i _ => qm w hw i ((F i).obj X))).trans ?_
    rw [← Finset.mul_sum, ← h.mass]
    change _ ≤ (r w).mass X at m
    linarith)
  have edge w (hw : w ∈ frontier s) : (r w).SumPrice (q w) F := by
    obtain ⟨P',h'⟩ := bd w hw
    have ws := hs.isClosed.frontier_subset hw
    have eq : r w = P' := (chart w ws).unique (funext h'.charge)
      ((h.disp h' (fun i => (c w ws i).disp)).mono (by norm_num))
    rw [eq]
    exact h'
  have cr : (r z).Complete := cp.deform _
  refine ⟨r z, cr, sumPrice_of_mass h.exact (congrFun (ch z hz)) (fun i => ?_) cr.regular ?_⟩
  · exact (((chart z hz).disp.symm.strict.trans
      ((h.strict i).trans (c z hz i).disp.strict)).mono (by norm_num)).sends
  · intro X
    simpa only [one_mul] using
      g.max_principle hs zero_le_one (fun w hw Y => by rw [(edge w hw).mass, one_mul]) hz X

end OAI.NumberTheory.Langlands.Price
