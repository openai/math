module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SurfaceAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Upper
import OAI.MeasureTheory.Langlands.ReverseFatou
import OAI.NumberTheory.Langlands.FundamentalCurve.Random.Basic
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.Score.PairLayer

/-!
# Surface inequality from geometry
-/

/-!
## Division for surface
-/

section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

open Random Filter Topology _root_.MeasureTheory
open scoped NNReal

variable {T L K V : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable [AddCommGroup V] {M : MirrorData L V}

theorem division : Division := by
  classical
  constructor
  intro T L K _ _ _ _ _ I h J _ e k Y he
  have aux (s : Finset J) :
      ∃ l Z, I.wt l = I.wt k - s.card ∧ I.mass k Y = I.mass l Z ∧
        ∀ x, (∀ j ∈ s, e j ≠ x) → Z x = Y x ∧ I.read k Y x = I.read l Z x := by
    induction s using Finset.induction with
    | empty => exact ⟨k,Y,by simp,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
    | @insert i s hi ih =>
      obtain ⟨l,Z,wt,hm,hz⟩ := ih
      obtain ⟨m,a⟩ := h.good.exists_pred l (e i)
      have yz := hz (e i) (fun j hj ne => hi (e.injective ne ▸ hj))
      have eq : set Z (e i) ⊥ = Z := by rw [← yz.1.trans (he i), set_self]
      refine ⟨m,set Z (e i) ⊤, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hi]; push_cast; linarith [a.wt]
      · rw [← a.mass, eq, hm]
      · intro x hx
        have n := (hx i (by simp)).symm
        rw [set_other n, ← h.good.read_off a Z n, eq]
        exact hz x fun j hj => hx j (by simp [hj])
  simpa [Set.mem_range] using aux Finset.univ

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

end
end

/-!
## Pass from strips to area inequality

Integrate the strip estimates, using the rank moment identity to
cancel the large term. Then send regularization error to zero;
reverse Fatou.
-/

section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

open MeasureTheory.Langlands Langlands

open Random Filter Topology _root_.MeasureTheory
open scoped NNReal

variable {T L K V : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable [AddCommGroup V] {M : MirrorData L V}


variable {D E : Degree L} {g a H : ℝ}

private theorem lower_limit {f : ℝ → EReal} (mf : Measurable f)
    {F : ℕ → ℝ → ℝ} (iF : ∀ n, Integrable (F n) ∧ g ≤ ∫ x, F n x)
    (h : ∀ x, (∀ n, F n x ≤ F 0 x) ∧ Tendsto (fun n => ↑(F n x)) atTop (𝓝 (f x))) :
    g ≤ eIntegral volume f := by
  let G n t := (F n t : EReal)
  have ij n := (iF n).1
  have l : g ≤ limsup (fun n => eIntegral volume (G n)) atTop := by
    refine le_limsup_of_frequently_le ?_
    apply Eventually.frequently (Eventually.of_forall fun n => ?_)
    unfold G
    rw [eIntegral_coe (ij n)]
    exact_mod_cast (iF n).2
  refine l.trans <| limsup_eIntegral_le
    (fun n => (ij n).upperIntegrable.1) mf.aemeasurable
    (fun _ => ij 0) (ij 0)
    (fun n => .of_forall fun x => EReal.coe_le_coe_iff.mpr ((h x).1 n))
    (.of_forall fun x => le_of_tendsto' (h x).2 fun n =>
      EReal.coe_le_coe_iff.mpr ((h x).1 n)) (.of_forall fun _ => tendsto_const_nhds)
    tendsto_const_nhds (.of_forall fun x => (h x).2.limsup_eq.le)

omit [CutOK L] in
theorem canopy_antitone (ha : 0 ≤ a) (hH : a ≤ H) : Antitone (canopy D E H a) := by
  intro t u h
  have h' := D.hn.ge_antitone h
  have l := E.reg_sub_le ha (D.hn.ge u) (D.hn.ge t)
  rw [rdist_of_le h'] at l
  unfold canopy
  nlinarith [rk_mono h']

/-- Corrected canopy integrand. -/
def slice (D E : Degree L) (B H a t : ℝ) : ℝ :=
  (Set.Ioc (-B) B).indicator (canopy D E H a) t -
    (Set.Ioc (-B) 0).indicator (fun _ => H * rk (⊤ : L) + E.total) t -
    H * (rk (D.hn.ge t) - if t ≤ 0 then rk (⊤ : L) else 0)

theorem integral_slice {B : ℕ} (ha : 0 ≤ a) (hH : a ≤ H)
    (h : StripBound (canopy D E H a) B
      (B * E.total + H * (B * rk (⊤ : L) + D.total) + g)) :
    Integrable (slice D E B H a) ∧ g ≤ ∫ t, slice D E B H a t := by
  have z : -(B:ℝ) ≤ 0 := by simp
  have l : Antitone (canopy D E H a) := canopy_antitone ha hH
  have i := (l.intervalIntegrable (a := -(B:ℝ)) (b := B) (μ := volume)).1.integrable_indicator
    measurableSet_Ioc
  have j : Integrable ((Set.Ioc (-(B:ℝ)) 0).indicator
      (fun _ => H * rk (⊤ : L) + E.total)) :=
    intervalIntegrable_const.1.integrable_indicator measurableSet_Ioc
  obtain ⟨k,e⟩ := Score.mean_by_layer D.hn_l1
  refine ⟨(i.sub j).sub (k.const_mul _), ?_⟩
  have low := h.le_integral l
  rw [intervalIntegral.integral_of_le (z.trans (by positivity))] at low
  unfold slice
  rw [integral_sub (i.sub' j) (k.const_mul _), integral_sub i j,
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le z, intervalIntegral.integral_const, smul_eq_mul,
    integral_const_mul, ← e, D.mean_hn]
  linarith only [low]

theorem Under.le_lovasz (h : Under D E g) (bd : D.hn.Bounded) :
    g ≤ E.lovasz D.hn := by
  obtain ⟨l,u,lo,hi⟩ := bd
  obtain ⟨B,h,hB,hB'⟩ := (h.and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-l))).and
     (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop u)))).exists
  choose H a strips using fun n : ℕ => h n (Nat.cast_nonneg n)
  refine lower_limit (E.measurable_layer _)
    (fun n => integral_slice (Nat.cast_nonneg n) (a n) (strips n)) ?_
  intro t
  rcases le_or_gt t (-(B:ℝ)) with ht|ht
  · have nonpos : t ≤ 0 := by linarith
    have e : D.hn.ge t = ⊤ := top_unique
      (by simpa [Score.ge_constant, show t ≤ l by linarith] using lo t)
    simp [slice, Set.indicator, not_lt.mpr ht,e,nonpos, Degree.layer]
  rcases lt_or_ge (B:ℝ) t with ht'|ht'
  · have pos : ¬t ≤ 0 := by linarith
    have e : D.hn.ge t = ⊥ := bot_unique
      (by simpa [Score.ge_constant, show ¬t ≤ u by linarith] using hi t)
    simp [slice, Set.indicator, not_le.mpr ht',pos,e,Degree.layer,E.bot]
  let b : ℝ := if t ≤ 0 then -E.total else 0
  have e H n : slice D E B H n t = E.reg n (D.hn.ge t) + b := by
    simp [slice,b,Set.indicator,ht,ht',canopy]
    split <;> ring
  have el : E.layer D.hn t = E (D.hn.ge t) + (b : EReal) := by
    unfold Degree.layer b
    split
    · rw [EReal.coe_neg, E.coe_total]; rfl
    · simp
  simp only [e,el,EReal.coe_add]
  constructor
  · intro n
    rw [Nat.cast_zero]
    exact add_le_add_left (E.reg_anti le_rfl (by positivity) _) _
  · exact (EReal.continuousAt_add (p := (E (D.hn.ge t), (b : EReal))) (by simp) (by simp)).tendsto.comp
      (((E.tendsto_reg _).comp tendsto_natCast_atTop_atTop).prodMk_nhds tendsto_const_nhds)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

end
end

/-!
## Inequality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

open Random Filter Topology _root_.MeasureTheory
open scoped NNReal

variable {T L K V : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable [AddCommGroup V] {M : MirrorData L V}


theorem Basic.bounded_tilted (hM : M.Basic) (x : V)
    {ι : Type} [Fintype ι] (s : ι → ℝ≥0) (F : ι → L) :
    (M.tilted x s F).hn.Bounded := by
  obtain ⟨l,u,a,b⟩ := hM.bounded x
  let m := ∑ i, (s i : ℝ)
  refine ⟨l-m,u+m,(Degree.constant_le_hn_iff ..).mpr fun z => ?_,
    (Degree.hn_le_constant_iff ..).mpr fun z => ?_⟩
  · have e : (M.tilted x s F).total = (M.d x).total + payment s F ⊤ := by
      apply EReal.coe_eq_coe_iff.mp
      rw [EReal.coe_add, Degree.coe_total, Degree.coe_total, tilted_apply]
    rw [tilted_apply,e]
    refine (add_le_add ((Degree.constant_le_hn_iff ..).mp a z) le_rfl).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have := payment_sub_le s F z ⊤
    rw [rdist_of_le le_top] at this
    unfold m
    linarith
  · rw [tilted_apply]
    refine (add_le_add ((Degree.hn_le_constant_iff ..).mp b z) le_rfl).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have h := payment_sub_le s F z ⊥
    rw [rdist_comm, rdist_of_le bot_le,rk_bot,show payment s F ⊥ = 0 by simp [payment]] at h
    unfold m
    linarith

theorem Realizes.law [AddCommGroup T] [Infinite T] [Random.API]
    {I : V → ℕ → Instrument T L K} (h : M.Realizes I) (hM : M.Basic) :
    M.SurfaceLaw := by
  have := division
  intro x y ι _ s r F fin
  exact (h.under hM fin).le_lovasz (hM.bounded_tilted x s F)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

end
end
