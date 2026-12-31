module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Art
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Pinwheel
import OAI.NumberTheory.Langlands.LatticeModifications.Sigma
import OAI.NumberTheory.Langlands.LatticeModifications.SimplexBasic

/-!
# Lifting the single-chip gain through slow slots
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fleet

open Filter _root_.Topology
set_option autoImplicit false

private lemma budget {s ε : ℝ} (hs : 0 < s) (he : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ (1-ε)*s < (1-e)^2*s := by
  have h : Continuous fun e : ℝ => (1-e)^2*s := by fun_prop
  have : ∀ᶠ e in 𝓝 0, e < 1 ∧ (1-ε)*s < (1-e)^2*s :=
    (eventually_lt_nhds zero_lt_one).and ((h.tendsto _).eventually (lt_mem_nhds <|
      mul_lt_mul_of_pos_right (by simpa using he) hs))
  exact (eventually_mem_nhdsWithin.and
    (this.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists

universe u

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  [GenericKit.{0}] {K : LabelKit} {M : RateAtlas K} {f : Fleet M p}

public theorem opens_of (br : f.Brisk l) (wi : f.Wings.{u} l) : f.Opens.{u} l := by
  intro shape B n
  obtain ⟨hood,hhood,br⟩ := br shape n B
  obtain ⟨Ω,hΩ,ff⟩ := footfall S n hood hhood
  refine ⟨Ω,hΩ,?_⟩
  intro I U C _ _ _ _ _ _ _ D hD y r A k b P v hshape hs hv hf hB hp hw
    a h H ha hh hH ε he
  subst shape
  obtain ⟨e,he,he',budget⟩ := budget (r.s0.sigma_pos A) he
  obtain ⟨δ,hδ,coil⟩ := hv.pinwheel hf.1 hB hD ff br hp hw ha hh hH he
  refine ⟨δ,hδ,?_⟩
  filter_upwards [coil,eventually_gt_atTop 0] with R coil hR X hacc hX hbase
  obtain ⟨m,N,hN,coil⟩ := coil X hacc hX hbase
  obtain ⟨J,hJ,wi⟩ := wi hv hs he he'
  obtain ⟨B,hB⟩ := hv.s.sigma.isBoundedUnder_le
  have hf' := hf
  have hslot : A.atSlot k = A := by
    ext c
    rw [Badges.mem_atSlot]
    exact and_iff_left_of_imp (fun hc =>
      Finset.mem_singleton.mp (hs ▸ Finset.mem_image_of_mem Badge.slot hc))
  unfold Station.Fast at hf'
  rw [hslot] at hf'
  refine ⟨J*N*B,?_⟩
  filter_upwards [coil,wi m,v.wide H,hB,hv.flight.top_speed hf',
    (hv.s.sigma.const_mul _).eventually (le_mem_nhds budget)]
    with i coil wi hW hB fast hbud
  obtain ⟨array,hx,hink⟩ := coil
  obtain ⟨lots,hl,hcost,hgain⟩ := wi (D i) (hD i) P b hf'.1 fast array
    (fun x hx' => (hx x hx').1) (mul_pos (v.width_pos _) ((ha.trans hh).trans hH))
    (mul_le_mul_of_nonneg_left hH.le (v.width_pos _).le) hink
  let c := r.capsule D (f.gears S.chassis) P A
  refine ⟨lots,fun x h => ⟨(hl x h).1.inside,hf.slot,(hx _ (hl x h).2).2⟩,?_,?_⟩
  · rw [r.quota_eq] at hcost
    apply hcost.trans
    change J*N*(c.unit i * _) ≤ _
    rw [mul_comm (c.unit i),← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB (mul_nonneg hJ.le hN)) (c.unit_pos _).le
  · let g := simplexVol (R • r.walk b) a
    have hg : 0 ≤ g :=
      simplexVol_nonneg (fun j => mul_pos hR ((hv.walk hf.1 hacc).pos j)) _
    have hn : 0 ≤ (H-h) * (X.area*g) * (v.width i * c.unit i) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hH.le) (mul_nonneg X.area_nonneg hg))
        (mul_nonneg (v.width_pos _).le (c.unit_pos _).le)
    refine le_trans ?_ (hgain _ hW)
    change (1-ε) * _ * (_ * _ * g) * (_ * c.unit i) ≤
      _ * (_ * _ * (_ * g)) * (c.unit i * _)
    exact le_trans (by apply le_of_eq; ring)
      ((mul_le_mul_of_nonneg_right hbud hn).trans_eq (by ring))

end OAI.NumberTheory.Langlands.LatticeModifications.Fleet
