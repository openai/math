module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wild.Problem.Candidate
import OAI.NumberTheory.Langlands.FundamentalCurve.Wild.Compare
import Mathlib.MeasureTheory.Measure.Support

/-!
# Invariance from the product inequality
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Wild

open WeilDegree UpperRam _root_.MeasureTheory Set Topology Function
open scoped ENNReal Pointwise

variable {V : Type} [Group V] [TopologicalSpace V] [WeilDegree V]
  [MeasurableSpace V] [BorelSpace V] [T2Space V] [SecondCountableTopology V]
  [LocallyCompactSpace V] [UpperRam V]

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
  [MeasurableSpace W] [BorelSpace W] [T2Space W] [SecondCountableTopology W]
  [LocallyCompactSpace W]

namespace Problem
variable (p : Problem W V)

variable {r : ℝ} {T : Set W}

/-- If T is a compact set of positive mass at depths ≥ r, the
product inequality shows that multiplying by T can only increase
mass on shallower bands, first short, then on the full band. -/
private lemma shift (hr : 0 < r) (hrT : ∀ x ∈ T, p.π x ∈ ram r)
    (hT : IsCompact T) (h1T : 1 ∉ T) (hp : 0 < p.σ T)
    {A B : Set W} (hA : MeasurableSet A) (hB : MeasurableSet B) (hsub : A * T ⊆ B)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    p.stripe a b A ≤ p.stripe a b B := by
  apply le_of_short hab (F := fun c d => p.stripe c d A) (G := fun c d => p.stripe c d B)
  · exact fun hc _ _ => p.stripe_bound (ha.trans hc) _ _
  · intro c d _ hcd hd
    rw [p.stripe_add hcd hd]
    exact ⟨rfl,rfl⟩
  intro d had hd
  obtain ⟨t,ht,ht'⟩ := exists_between hp
  let ε := t.toReal
  have hfin : t ≠ ∞ := (ht'.trans_le le_top).ne
  have hε : 0 < ε := ENNReal.toReal_pos ht.ne' hfin
  let c := max a (d - ε)
  have hc : a ≤ c := le_max_left ..
  have hcd : c < d := max_lt had (sub_lt_self _ hε)
  refine ⟨c,⟨hc,hcd⟩,?_⟩


  have hm : p.stripe c d A ≤ p.σ T :=
    (p.stripe_bound (ha.trans hc) d A).trans
      ((ENNReal.ofReal_le_ofReal (show d-c ≤ ε by rw [sub_le_comm]; exact le_max_right ..)).trans
        ((ENNReal.ofReal_toReal hfin).le.trans ht'.le))
  rw [stripe,Measure.restrict_apply hA] at hm ⊢
  rw [Measure.restrict_apply hB]
  have := p.law.finite.innerRegular
  rw [(hA.inter p.mband).measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup₂_le fun hKA hK => ?_
  have deepT : T ⊆ p.π ⁻¹' deep V := fun _ hx => ⟨_,hr,hrT _ hx⟩
  have hBT : K * T ⊆ B ∩ (p.π ⁻¹' band V c d) := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    refine ⟨hsub ⟨_,(hKA hx).1,_,hy,rfl⟩,?_⟩
    rw [mem_preimage,map_mul]
    exact band_mul (hKA hx).2 (deepT hy)
      (UpperRam.antitone (hd.trans hb) (hrT y hy)) hcd.le
  have hne : 1 ∉ (p.π ⁻¹' band V c d) := by simp [one_notMem_band]
  apply le_trans _ (measure_mono hBT)
  have hm' : p.σ K ≤ p.σ T := (measure_mono hKA).trans hm
  exact (le_min le_rfl hm').trans (p.law.mul hK hT (fun _ hx => (hKA hx).2.1) deepT
    (fun hx => hne (hKA hx).2) h1T (fun hx => hne (hBT hx).2))

lemma ae_step (r : ℝ) : ∀ᵐ x ∂p.σ, p.π x ∈ ram r → x ∈ p.step r := by
  rcases le_or_gt r 0 with hr|hr
  · simp [p.step_nonpos hr, ram_of_nonpos _ hr, p.step_inertia_iff]
  let S := p.π ⁻¹' (ram (W := V) r : Set V)
  have hS : IsClosed S := (UpperRam.closed r).preimage (map_continuous p.π)
  apply (ae_restrict_iff' hS.measurableSet).mp
  filter_upwards [Measure.support_mem_ae, ae_restrict_mem hS.measurableSet] with x hx hxS
  by_cases hx1 : x = 1
  · simp [hx1]
  refine p.mem_step.mpr ⟨hxS,?_⟩
  intro a b ha hab hb
  have := p.stripe_finite ha b
  apply rightStab_of_tube
  intro A B U hA hB hU hAB
  obtain ⟨K,hK,hxK,hKU⟩ := exists_compact_subset
    ((isOpen_interior (s := U)).sdiff isClosed_singleton)
    (show x ∈ interior U \ {1} from ⟨mem_interior_iff_mem_nhds.mpr hU,hx1⟩)
  have hp := (Measure.mem_support_iff_forall _).mp hx K (mem_interior_iff_mem_nhds.mp hxK)
  rw [Measure.restrict_apply hK.measurableSet] at hp
  refine p.shift hr (fun _ hy => hy.2) (hK.inter_right hS)
    (fun hy => (hKU hy.1).2 rfl) hp hA.measurableSet hB.measurableSet ?_ ha hab.le hb
  rintro _ ⟨u,hu,y,hy,rfl⟩
  exact hAB ⟨_,hu,_,interior_subset (hKU hy.1).1,rfl⟩

lemma ae_stripe_step (a b : ℝ) : ∀ᵐ x ∂p.stripe a b, x ∈ p.step a :=
  (ae_restrict_iff' p.mband).mpr ((p.ae_step a).mono fun _ hx hx' => hx hx'.2.1)

lemma stripe_max (A : Set W) (hA : MeasurableSet A) :
    p.σ A = ⨆ n : ℕ, p.stripe 0 n A := by
  have h1 : ∀ᵐ x ∂p.σ, x ≠ 1 := by simpa [ae_iff] using p.law.finite.zero
  have hd : ∀ᵐ x ∂p.σ, p.π x ∈ deep V := by
    rw [ae_iff]
    exact (p.law.proj _ measurableSet_deep.compl (by simp)).trans (ae_iff.mp wild_ae_deep)
  let S (n : ℕ) := A ∩ (p.π ⁻¹' band V 0 n)
  have hs : Monotone S := by
    intro n m hnm x
    rintro ⟨hA,h,h0,h1⟩
    exact ⟨hA,h,h0,fun hx => h1 (UpperRam.antitone (Nat.cast_le.mpr hnm) hx)⟩
  simp_rw [stripe,Measure.restrict_apply hA]
  rw [← hs.measure_iUnion]
  apply le_antisymm _ (measure_mono (iUnion_subset fun _ => inter_subset_left))
  apply measure_mono_ae
  filter_upwards [h1,hd,ae_all_iff.mpr (fun n : ℕ => p.ae_step n)] with x hx hx' e
  intro hxA
  obtain ⟨n,hn⟩ : ∃ n : ℕ, p.π x ∉ ram (n : ℝ) := by
    by_contra! h
    apply hx
    rw [← Subgroup.mem_bot,← p.bot_step,Subgroup.mem_iInf]
    intro r
    obtain ⟨n,hn⟩ := exists_nat_gt r
    exact p.anti_step hn.le (e n (h n))
  exact mem_iUnion.mpr ⟨n,hxA,hx',by rw [ram_zero]; exact deep_le hx',hn⟩

end Problem

end OAI.NumberTheory.Langlands.FundamentalCurve.Wild
