module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Beam
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Glow
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Geometry

/-!
# Guarded projection

One cut yields a full nonlinear reading on the wanted side. Cutting
twice only gives linear readings (`Flame`), but that suffices for
all uses of projection to an interior sector.

A stability statement in terms of price increments (`Deal.Step`)
lets us insert projections and recover all but a controlled cost by
peeling fresh keys, even though the gross tap prices might be large.

The parameter `U` can be very large: the add-on to log size grows
linearly in `log U`, while loss decreases like `1/U`. Making `U`
large also helps meet the assumption `w ≤ U` for large inputs.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open MT Analysis.Langlands.Square NumberField Filter
open Real hiding Angle

public abbrev GateLarge (U : ℝ) : Prop := 50 ≤ U ∧ area⁻¹ ≤ U

variable {W : Web} [Calibrated W] {K : GField} {s t : Set ℕ}
  {x y : Ω → 𝓞 K} {w H U : ℝ}

namespace Gate

/-- A single cut. -/
structure Splits (g : Gate) (a b : Cut) : Prop where
  in_region : Region a
  out_region : Region b
  sub : b ⊆ a
  inside : ∀ z ∈ b, g.pass z
  cut : ∀ z ∈ arc, z ∈ a → g.pass z → z ∈ b

lemma isTap (g : Gate) (X H : ℝ) : IsTap (g.heat X H) :=
  .sup (.aff ..) (IsTap.const _)

omit [Calibrated W] in
lemma hot_tap {B : Bank} [Meter B] {m : Model B} {R : Type} {x : Ω → R}
    {p} (hp : IsTap p) (hx : m.Hot x) : m.Tap p x := by
  obtain ⟨C,hC⟩ := hp.bound
  exact (hx C).mono (reg_const _) hp.reg (ae_arc.mono
    (fun a ha => (le_abs_self _).trans (hC a ha)))

lemma project {g : Gate} {a b : Cut} (h : g.Splits a b)
    (hst : Space s t)
    (hU : GateLarge U) (hH : 0 ≤ H) (hw : 0 ≤ w) (hw' : w ≤ U+18*log U)
    (bx : Beam W s a x) (wx : Fits x w) :
    ∃ (d : Deal W) (y : Ω → 𝓞 K),
      d.Step s t (K.d * chi W.δ H / U / 2) ∧
      Beam W t b y ∧ Fits y (w+18*log U) ∧
      ∀ i m, d.ask i m → m.Tap (patch b H) (y-x) := by
  have hU0 : 0 ≤ U := le_trans (by norm_num) hU.1
  obtain ⟨r,hr,hwr,hprice⟩ := g.price_ball K hU.1 hU.2 hw hw' hH W.nonneg
    h.in_region.meas h.out_region.meas h.sub h.cut
  have := nonempty_ball (K := K) hr
  obtain ⟨f,hf⟩ := Bright.fresh (W := W) h.out_region (Ball K r) hst.inf.nonempty
  let y := fun a => (f a).val
  have by' : Bright W (t \ s) b y (log (Nat.card (Ball K r))) :=
    hf.encode Subtype.val_injective
  have yr : ∀ a, SmallAt (y a) r := fun a => (f a).property
  have by0 := by'.toBeam.mono Set.sdiff_subset
  have bd : Beam W t a (y-x) :=
    (by0.widen h.out_region.meas h.in_region.meas h.sub).sub (bx.mono hst.st) h.in_region
  let p := g.heat (U^5) H
  have hp : IsTap p := g.isTap _ _
  have pn : ∀ᵐ z ∂ω, 0 ≤ p z := Eventually.of_forall g.heat_nonneg
  let L := log (Nat.card (Ball K (r+exp w)))
  let d := tap W p (y-x) (L*charge W.δ p a)
  have gd : d.Good t :=
    bd.good h.in_region.meas hp pn (log_card_range_le (fun a => (yr a).sub (wx a)))
  refine ⟨d,y,⟨hst.st,gd,?_⟩,by0,fun a => (yr a).mono hwr,?_⟩
  · refine earn_decouple (UsesCtx.tap hp by'.uses) gd ?_ ?_
    · rw [by'.exact_price hp pn]
      exact sub_le_comm.mp hprice
    · intro m hm hot
      change m.Tap p (y-x) at hm
      have hx := hot_tap hp (hot (bx.uses.mono (fun _ h he => he.2 h)))
      rw [← sub_add_cancel y x]
      exact (hm.pair hx hp).map (fun z => z.1 + z.2)
  · intro i m hm
    change m.Tap p (y-x) at hm
    apply hm.mono hp.reg (reg_patch h.out_region.meas H)
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ b
    · rw [patch,Set.indicator_of_mem hz]
      exact g.warm (pow_nonneg hU0 5) hH (h.inside z hz)
    · rw [patch,Set.indicator_of_notMem hz]
      exact g.heat_nonneg _

variable {i : Face} {l u : ℝ}

lemma suffix_gate (hl : -1 ≤ l) (hl' : l ≤ 1) :
    ∃ g : Gate, g.Splits Set.univ ({i} ×ˢ Set.Icc l 1) := by
  refine ⟨⟨i,l,1,abs_le.mpr ⟨hl,hl'⟩,abs_one⟩,
    ⟨region_univ,Region.prod _ Set.ordConnected_Icc,Set.subset_univ _,?_,?_⟩⟩
  · intro z hz
    exact ⟨hz.1, mul_nonneg zero_le_one (sub_nonneg.mpr hz.2.1)⟩
  · intro z hz _ he
    have h : 0 ≤ (1:ℝ) * (z.2 - l) := he.2
    rw [one_mul,sub_nonneg] at h
    exact ⟨he.1,h,hz.2.2⟩

lemma left_gate (hu : -1 ≤ u) (hu' : u ≤ 1) :
    ∃ g : Gate, g.Splits ({i} ×ˢ Set.Icc l 1) ({i} ×ˢ Set.Icc l u) := by
  refine ⟨⟨i,u,-1,abs_le.mpr ⟨hu,hu'⟩,by norm_num⟩,
    ⟨Region.prod _ Set.ordConnected_Icc,Region.prod _ Set.ordConnected_Icc,
      (fun _ h => ⟨h.1,h.2.1,h.2.2.trans hu'⟩),?_,?_⟩⟩
  · intro z hz
    refine ⟨hz.1,?_⟩
    change 0 ≤ (-1:ℝ) * (z.2 - u)
    rw [neg_one_mul,neg_sub,sub_nonneg]
    exact hz.2.2
  · intro z _ hz he
    have h : 0 ≤ (-1:ℝ) * (z.2 - u) := he.2
    rw [neg_one_mul,neg_sub,sub_nonneg] at h
    exact ⟨he.1,hz.2.1,h⟩

end Gate

variable {i : Face} {S : Cut}

public lemma GateLarge.log_nonneg (hU : GateLarge U) : 0 ≤ log U :=
  Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 50).trans hU.1)

/-- Guarded projection to an arbitrary closed sector. -/
public lemma project
    (hst : Space s t) (hS : Sector i S)
    (hU : GateLarge U) (hH : 0 ≤ H) (hw : 0 ≤ w) (hw' : w ≤ U)
    (hx : Uses s x) (wx : Fits x w) :
    ∃ (d : Deal W) (y : Ω → 𝓞 K),
      d.Step s t (K.d * chi W.δ H / U) ∧
      Beam W t S y ∧ Fits y (w+36*log U) ∧
      ∀ i m, d.ask i m → Flame m S H (y-x) := by
  obtain ⟨l,u,hl,hlu,hu,rfl⟩ := hS
  obtain ⟨_,g⟩ := Gate.suffix_gate (i := i) hl (hlu.trans hu)
  obtain ⟨_,f⟩ := Gate.left_gate (i := i) (l := l) (hl.trans hlu) hu
  obtain ⟨_,hs,ht⟩ := hst.half
  have nn : 0 ≤ 18*log U := mul_nonneg (by norm_num) hU.log_nonneg
  obtain ⟨d,y,hd,by',wy,p⟩ := Gate.project (W := W) g hs hU hH hw
    (hw'.trans (le_add_of_nonneg_right nn)) (Beam.univ hx) wx
  obtain ⟨d',z,hd',bz,wz,q⟩ := Gate.project f ht hU hH
    (add_nonneg hw nn) (add_le_add hw' le_rfl) by' wy
  refine ⟨d+d',z,?_,bz,wz.mono (le_of_eq (by ring)),?_⟩
  · simpa only [add_halves] using hd.add hd'
  · intro j m h
    exact (Flame.of_patch (q _ _ h.2) f.out_region.meas hH).through
      ((Flame.of_patch (p _ _ h.1) f.in_region.meas hH).narrow f.in_region.meas
        f.out_region.meas f.sub hH)

/-- Suffix-sector variant: a single gate, hence nonlinear reading. -/
public lemma project_suffix
    (hst : Space s t)
    (hS : ∃ i l, -1 ≤ l ∧ l ≤ 1 ∧ S = {i} ×ˢ Set.Icc l 1)
    (hU : GateLarge U) (hH : 0 ≤ H) (hw : 0 ≤ w) (hw' : w ≤ U)
    (hx : Uses s x) (wx : Fits x w) :
    ∃ (d : Deal W) (y : Ω → 𝓞 K),
      d.Step s t (K.d * chi W.δ H / U) ∧
      Beam W t S y ∧ Fits y (w+36*log U) ∧
      ∀ i m, d.ask i m → m.Tap (patch S H) (y-x) := by
  obtain ⟨i,l,hl,hl',rfl⟩ := hS
  obtain ⟨_,g⟩ := Gate.suffix_gate (i := i) hl hl'
  obtain ⟨d,y,hd,b,w,p⟩ := Gate.project (W := W) g hst hU hH hw
    (by linarith [hU.log_nonneg]) (Beam.univ hx) wx
  have hs := chi.nonneg W.nonneg hH
  have hU' : 0 < U := lt_of_lt_of_le (by norm_num) hU.1
  exact ⟨d,y,hd.weaken (half_le_self (by positivity)), b, w.mono (by linarith [hU.log_nonneg]),p⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
