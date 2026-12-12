module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.GapControl
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.HomogeneousFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Area
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.FieldTails
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatDepthIntegrability
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFieldDistance
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatWalkLimit

/-!
# Transfer compact-set cheap comparisons to heat control

*Arithmetic estimates* §F14. The proof uses
`Press` and `ThermalInput` for related Lip/budget/gauge calculations (also Vector.Till).
A quantitative version of finite-band comparisons.
Apply SurfaceMetric.TailMetricEstimates using a Lip reference field.
The input is cheap compact-local comparison fields in larger spaces,
given by CuspComparison.
Output is global d₂ small.
Then transfer cost & motion bounds by EVI and embedding invariance:
we apply a finite-band estimate (`transfer`, `pay`) and then pad energy
and motion limits (`gentle`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open SurfaceMetric SurfaceEnergy SurfaceEnergy.Heat StateSpace Filter
open scoped Topology NNReal UpperHalfPlane MatrixGroups
open MeasureTheory OAI.NumberTheory.Transcendence.Schanuel CAT

/-- Local dependency context. -/
class Boiler : Prop where
  spark : CuspComparison.MonodromyFlowLaws
  stove : Stove.{1}
  functorial : Functorial.{1,1}
  pad : StateLaws
  ap : ArenaPricing
  pp : StateCosts
  fp : Expo.FinitePricing
  hp : HeatPricing
  harbor : Harbor
  lub : Lub
  gridBounds : GridBounds.{1}
  taper : CoverEnergyLaws.{1}
  brine : TailMetricEstimates.{1}
  keel : Keel

namespace Boiler
attribute [scoped instance] spark stove functorial pad ap pp fp hp harbor lub gridBounds taper brine keel
theorem of_prerequisites : CuspComparison.MonodromyFlowLaws → Stove.{1} → Functorial.{1,1} → StateLaws →
    ArenaPricing → StateCosts → Expo.FinitePricing → HeatPricing →
    Harbor → Lub → GridBounds.{1} → CoverEnergyLaws.{1} → TailMetricEstimates.{1} → Keel →
    Boiler := @mk
end Boiler

namespace Steam
open scoped Boiler ENNReal

variable (R : LevelThreeModel)

lemma coast [Boiler] : Coast R.g R.p := Harbor.coast R.fleet R.fits

lemma area_pos [Boiler] : 0 < R.g.area.real Set.univ :=
  letI := Harbor.finite (coast R); measureReal_univ_pos

lemma budget [Boiler] (L : ℝ≥0) :
    ∃ P : ℝ, 0 ≤ P ∧
      ∀ {X : Type 1} [MetricSpace X] [Space X] [CompleteSpace X] [WSpace X]
        {B : Form X} {ρ : deck R.p →* (X ≃ᵢ X)}
        (_ : Ready (k := .hyp) R.g B ρ)
        {b : ℍ → X}, Admissible R.g ρ b → LipschitzWith L b → B.J R.p b ≤ P := by
  obtain ⟨r,hr⟩ := Depth.exists_ge R.g L
  have := (Lub.sound (coast R)).wallet r
  refine ⟨(((2 : ℝ≥0∞) • r.wallet R.g) Set.univ).toReal, ENNReal.toReal_nonneg,
    fun {X _ _ _ _ B ρ} v {b} hb lip => ENNReal.toReal_mono (by simp; finiteness) ?_⟩
  have span : r.Span R.g R.p b := fun x => (ConformalMetric.pitch_tension
    (((Keel.mile R.fleet.toModel R.fits).local_eq x).mono fun _ => Eq.symm)).mp
      ((pitch_of_lipschitzOnWith lip.lipschitzOnWith univ_mem).mono (hr _))
  exact (GridBounds.solvent (coast R) hb).bill_le B v.valid.toLocal v.preserves r span _

variable [Boiler]
abbrev shore : Expo R.p := .shore R.g (coast R)
abbrev schedule (X : Type 1) [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]
    [Nonempty X] [DiskSpace X] [PureSpace X] : (shore R).Schedule X :=
  Expo.FinitePricing.schedule _ _

open Touchdown Nozzle

section
variable {Y : Type 1} [MetricSpace Y] [CompleteSpace Y] [Space Y] [WSpace Y]
    [DiskSpace Y] [PureSpace Y] {σ : deck R.p →* (Y ≃ᵢ Y)}

lemma steady (maps : ∀ γ, WMap (σ γ)) (fin : Finite σ.range)
    {B : Form Y} (v : B.Valid) (pres : ∀ γ, B.MapsTo B (σ γ)) :
    Ready (k := .hyp) R.g B σ :=
  ⟨R.fleet, R.fits, v, maps, pres, (CoverEnergyLaws.canopy (coast R) v maps pres fin).convex⟩

-- Same transfer as Stamp.Scale.expo, under Boiler (not Press), price form
lemma laden [Digit] {A : Arena} [A.Spry] {X : Type} [Alphabet X]
    {ρ : deck R.p →* Equiv.Perm X} {f : ℍ → A X} (hf : A.House R.g ρ f)
    (maps : ∀ γ, WMap (σ γ)) (fin : Finite σ.range)
    {i : A X → Y} (wet : WMap i) (iso : Isometry i)
    (intertwines : ∀ γ x, i (A.monodromy ρ γ x) = σ γ (i x)) :
    (shore R).Tame σ (i ∘ f) ∧ (shore R).cash (i ∘ f) = A.price R.p f := by
  obtain ⟨t,c⟩ := ArenaPricing.via_cash A (shore R) hf
  obtain ⟨r,hr⟩ := hf.admissible.span
  have post : (shore R).Tame σ (i ∘ f) := ⟨fin, maps,
    fun γ z => by simp only [Function.comp_apply,t.eqv γ z,intertwines],
    r,hr.nonexp (fun _ _ => le_of_eq (iso.dist_eq ..))⟩
  have : Nonempty Y := ⟨i (f UpperHalfPlane.I)⟩
  exact ⟨post, ((schedule R (A X)).embedding wet iso t post).trans c.symm⟩

omit [CompleteSpace Y] [Space Y] [DiskSpace Y] [PureSpace Y] in
private lemma admissible {f : ℍ → Y} (h : (shore R).Tame σ f) : Admissible R.g σ f :=
  ⟨h.eqv, h.span⟩

end

variable [Digit] {I : Type} [Finite I]
open scoped Alphabet

/-! ## Insert TailMetricEstimates on enlarged fields -/

private lemma enter {A : Arena} [A.FlagInterpolation] [A.Fold] {n : ℕ}
    (p : CuspComparison.JointEstimates R (coast R) A I n) (b f : ℍ → ComplexState A .unit I) (z : ℍ) :
    dist (p.enter (band b n z)) (p.enter (band f n z)) ≤ dist (b z) (f z) := by
  rw [p.iso.dist_eq]
  exact ((lipschitz_restrict (radial n)).dist_le_mul (b z) (f z)).trans (by simp)

private lemma brine (L : ℝ≥0) {u : ℝ} (hu : 0 < u) :
    ∃ K : Set ℍ, IsCompact K ∧ ∃ C P : ℝ, 0 < C ∧
    ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
      {b f : ℍ → ComplexState A .unit I},
      AdmissibleBalancedField R b → AdmissibleBalancedField R f → LipschitzWith L b →
      ∀ {D E : ℝ} (_ : ∀ z, dist (b z) (f z) ^ 2 ≤ D) (_ : 0 ≤ E)
      {n : ℕ} (p : CuspComparison.JointEstimates R (coast R) A I n),
      let g := p.enter ∘ band f n
      (∀ z ∈ K, dist (g z) (p.field z) ^ 2 ≤ E) →
      d₂ R.g R.p g p.field ^ 2 ≤ u * D + C * (P + p.cost + E) := by
  obtain ⟨P, -, cap⟩ := budget R L
  obtain ⟨K, hK, C, hC, triple⟩ := TailMetricEstimates.triple.{1} R.fleet R.fits u hu
  refine ⟨K, hK, C, P, hC, ?_⟩
  intro A _ _ _ b f hb hf lip D E d hE n p g close
  have j := p.tame
  obtain ⟨B,v,m⟩ := (schedule R _).primitive j
  have rd := steady R j.maps j.finite v m
  have post {x : ℍ → ComplexState A .unit I} (hx : AdmissibleBalancedField R x) :=
    (laden R (hx.house.restrict (coast R) (.radius n)).1 j.maps j.finite p.wet p.iso p.intertwine).1
  have ab := admissible R (post hb)
  refine (triple v j.maps m j.finite ab (admissible R (post hf)) (admissible R j)
    (Real.sqrt_nonneg D) (Real.sqrt_nonneg E)
    (fun z => (enter R p b f z).trans (Real.le_sqrt_of_sq_le (d z)))
    (fun z hz => Real.le_sqrt_of_sq_le (close z hz))).trans ?_
  rw [Real.sq_sqrt ((sq_nonneg _).trans (d UpperHalfPlane.I)), Real.sq_sqrt hE]
  gcongr
  · exact cap rd ab (by simpa using! p.iso.lipschitzWith.comp ((lipschitz_restrict (radial n)).comp lip))
  · exact ((schedule R _).eq j v m).ge

/-! ## Delta estimate -/

omit [Boiler] [Digit] in
private lemma steam {δ t J τ : ℝ} (h : δ^2 ≤ τ/16) (g : t * J ≤ τ/8) : Mist t δ J τ := by
  have o := sq_nonneg δ
  have u : √(2*t*J)^2 ≤ τ/4 :=
    if v : 0 ≤ 2*t*J then (Real.sq_sqrt v).trans_le (by linarith) else by
      rw [Real.sqrt_eq_zero_of_nonpos (not_le.mp v).le]; linarith
  exact ⟨by linarith, by linarith [sq_nonneg (2*δ - √(2*t*J))], by linarith⟩

variable {α : Type} {l : Filter α} {A : α → Arena} [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold]
  [∀ i, (A i).Spry] {k : α → ℝ}

local notation "I₀" => UpperHalfPlane.I

/-- Quantitative global comparison. -/
theorem transfer (g : Tendsto k l atTop)
    {f a b : ∀ i, ℍ → ComplexState (A i) .unit I} {L : ℝ≥0}
    (bf : ∀ i, Balanced (f i)) (ba : ∀ i, Balanced (a i)) (bb : ∀ i, Balanced (b i))
    (lf : ∀ i, LocallyLipschitz (f i)) (lb : ∀ i, LipschitzWith L (b i))
    (near : Tendsto (fun i => dist (f i I₀) (a i I₀)^2 / Real.log (k i)) l (𝓝 0))
    (cost : ∃ W > 0, ∀ᶠ i in l, dist (b i I₀) (a i I₀)^2 ≤ W * Real.log (k i)) :
    Nozzle.Test l k R (coast R) f a b := by
  have r := Real.tendsto_log_atTop.comp g
  have point {w} (hw : 0 < w) :
      ∀ᶠ i in l, ∀ z, dist (f i z) (a i z)^2 ≤ w * Real.log (k i) := by
    filter_upwards [r.eventually (eventually_gt_atTop 0), near.eventually (gt_mem_nhds hw)]
      with i hp hd z
    rw [(bf i).fixed (ba i) z I₀]
    exact ((div_lt_iff₀ hp).mp hd).le
  have ob : ∃ W : ℝ, 0 < W ∧ ∀ᶠ i in l, ∀ z, dist (b i z) (f i z)^2 ≤ W * Real.log (k i) := by
    obtain ⟨u,h,c⟩ := cost
    refine ⟨4*u, by positivity, ?_⟩
    filter_upwards [c, point h] with i hi hz z
    rw [(bb i).fixed (bf i) z I₀]
    exact (pow_le_pow_left₀ dist_nonneg (dist_triangle_right _ _ (a i I₀)) _).trans
      (add_sq_le.trans (by linarith only [hi,hz I₀]))
  refine ⟨ob, ?_⟩
  intro U hU K' hK' ε he
  obtain ⟨W,hW,c⟩ := ob
  obtain ⟨u,hu,x⟩ := exists_between (show 0 < ε/48/W by positivity)
  obtain ⟨K,hK,C,P,hC,br⟩ := brine (I := I) R L hu
  obtain ⟨η,hη,y⟩ := exists_between (show 0 < min (ε/4) (min (ε/192/C) (ε/8/U)) by positivity)
  rw [lt_min_iff, lt_min_iff, lt_div_iff₀ hC, lt_div_iff₀ hU] at y
  refine ⟨_, hK.union hK', η, hη, ?_⟩
  filter_upwards [point hη, c, g.eventually (eventually_gt_atTop 1),
    r.eventually (eventually_ge_atTop (C * (P + U) / (ε/48)))]
    with i ip ic k1 big n p j close first
  have rp := (Real.log_pos k1).le
  have good z (hz : z ∈ K ∪ K') : dist (first z) (p.field z)^2 ≤ 4*η*Real.log (k i) := by
    refine (pow_le_pow_left₀ dist_nonneg ((dist_triangle _ _ _).trans
      (add_le_add_left (enter R p (f i) (a i) z) _)) _).trans (add_sq_le.trans ?_)
    linarith only [ip z, close z hz]
  refine ⟨fun z hz => (good z (.inr hz)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [y.1]) rp), fun t ht hi => steam ?_ ?_⟩
  · refine (br ((bb i).heated (lb i).locallyLipschitz R)
      ((bf i).heated (lf i) R) (lb i) ic (by positivity)
      p (fun z hz => good z (.inl hz))).trans ?_
    rw [Function.comp_apply, div_le_iff₀ (by positivity)] at big
    have m := j.trans (div_le_self hU.le k1.le)
    linarith only [big, mul_le_mul_of_nonneg_left m hC.le,
      mul_le_mul_of_nonneg_right ((lt_div_iff₀ hW).mp x).le rp,
      mul_le_mul_of_nonneg_right y.2.1.le rp]
  · refine (mul_le_mul_of_nonneg_left j ht).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans k1)]
    linarith only [mul_le_mul_of_nonneg_right hi hU.le, mul_le_mul_of_nonneg_right y.2.2.le
      (mul_nonneg (zero_lt_one.trans k1).le rp)]

/-! ## Heat costs -/

private theorem pay {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {f : ℍ → ComplexState A .unit I}
    (hf : AdmissibleBalancedField R f) {s τ : ℝ} (hs : 0 ≤ s) {n : ℕ} (p : CuspComparison.JointEstimates R (coast R) A I n) :
    let y := band f n
    let z := flow (k := .hyp) y s
    Mist s (d₂ R.g R.p (p.enter ∘ y) p.field) p.cost τ →
    max (d₂ R.g R.p z y ^ 2) (s * A.price R.p z) ≤ τ := by
  intro y z mist
  have hy : A.House R.g (bandPerm R I n) y := (hf.house.restrict (coast R) (.radius n)).1
  have run := Stove.ready (HeatPricing.arena A R.fleet R.fits _) hy.admissible
  have j := p.tame
  obtain ⟨B,v,m⟩ := (schedule R _).primitive j
  have post {x} (hx : A.House R.g (bandPerm R I n) x) :=
    laden R hx j.maps j.finite p.wet p.iso p.intertwine
  have x := Stove.ready (steady R j.maps j.finite v m) (admissible R (post hy).1)
  have commute := (Functorial.post run.toLit p.wet).2 s hs
  have cost : p.cost = B.J R.p p.field := (schedule R _).eq j v m
  rw [cost] at mist
  apply max_le
  · have move := pow_le_pow_left₀ (d₂_nonneg ..) (x.motion (admissible R j) hs) 2
    erw [d₂_sq, commute] at move
    have e : gap R.p (p.enter ∘ z) (p.enter ∘ y) = gap R.p z y := by
      funext a
      unfold gap
      split
      · exact p.iso.dist_eq _ _
      · rfl
    erw [d₂_sq, ← e]
    exact move.trans mist.spread
  · obtain ⟨t,e⟩ := post (Arena.house_iff.mpr (run.flow_adm hs))
    erw [← e, (schedule R _).eq t v m, ← commute]
    refine le_trans ?_ mist.drip
    have linear {s d a h w : ℝ} (e : d^2 + 2*s*a ≤ h^2 + 2*s*w) :
        s*a ≤ s*w + h^2/2 := by linarith only [e, sq_nonneg d]
    exact linear (x.evi (admissible R j) hs)

omit [Digit] [Boiler] in
private lemma settle {d s j C : ℝ} {p q : ℕ → ℝ}
    (hs : 0 ≤ s) (hd : 0 ≤ d)
    (bounds : ∀ᶠ n in atTop, max (p n ^ 2) (s * q n) ≤ C)
    (jl : ∀ b < j, ∀ᶠ n in atTop, b < q n)
    (dl : ∀ b < d, ∀ᶠ n in atTop, b < p n) :
    max (d ^ 2) (s * j) ≤ C := by
  obtain ⟨n,h⟩ := bounds.exists
  have c := (sq_nonneg _).trans ((le_max_left ..).trans h)
  apply max_le
  · suffices d ≤ √C from (pow_le_pow_left₀ hd this 2).trans (Real.sq_sqrt c).le
    by_contra! z
    obtain ⟨m,hm,z⟩ := (bounds.and (dl _ z)).exists
    exact z.not_ge (Real.le_sqrt_of_sq_le ((le_max_left ..).trans hm))
  · rcases hs.eq_or_lt with h | h
    · simpa [← h]
    rw [mul_comm, ← le_div_iff₀ h]
    by_contra! z
    obtain ⟨m,hm,z⟩ := (bounds.and (jl _ z)).exists
    exact z.not_ge ((le_div_iff₀ h).mpr ((mul_comm ..).le.trans ((le_max_right ..).trans hm)))

/-- Integrated squared motion and time-weighted cost. -/
def debt {A : Arena} (s : ℝ) (f : ℍ → ComplexState A .unit I) :=
  max (d₂ R.g R.p (simmer f s) f ^ 2) (s * price R.p (simmer f s))

/-- Transfer to the pad estimate by testing against cheap comparisons. -/
theorem gentle [Nonempty I] (g : Tendsto k l atTop)
    {s : α → ℝ}
    (hs : ∀ i, 0 ≤ s i)
    (gs : Tendsto (fun i => s i / (k i * Real.log (k i))) l (𝓝 0))
    {f b : ∀ i, ℍ → ComplexState (A i) .unit I} {a : ∀ i, ComplexState (A i) .unit Unit}
    (tf : ∀ i, AdmissibleBalancedField R (f i))
    (test : Nozzle.Test l k R (coast R) f (fun i => CuspComparison.constellation I (a i)) b)
    (cheap : CuspComparison.CompatibleActivation l k a) :
    CuspComparison.Gentle l R.p f k s := by
  have gr := (Real.tendsto_log_atTop.comp g).eventually (eventually_gt_atTop 0)
  have vanish : Tendsto (fun i => debt R (s i) (f i) / Real.log (k i)) l (𝓝 0) := by
    refine tendsto_order.2 ⟨fun _ h => gr.mono fun _ hr =>
      h.trans_le (div_nonneg ((sq_nonneg _).trans (le_max_left ..)) (le_of_lt hr)), ?_⟩
    intro δ hδ
    obtain ⟨U,hU,coupons⟩ := cheap R (coast R) I
    obtain ⟨ε,hε,hi⟩ := exists_between hδ
    obtain ⟨K,hK,η,hη,estimate⟩ := test.transfer U hU ∅ isCompact_empty ε hε
    filter_upwards [gr, g.eventually (eventually_gt_atTop 0), estimate,
      gs.eventually (gt_mem_nhds hη), coupons K hK η hη] with i hr k est t offers
    obtain ⟨jl,dl⟩ := HeatPricing.limits _ R.fleet R.fits (tf i).house (hs i)
    refine lt_of_le_of_lt ((div_le_iff₀ hr).mpr (settle (hs i) (d₂_nonneg ..) ?_ jl dl)) hi
    exact offers.mono fun n ⟨p,j,h⟩ => pay R (tf i) (hs i) p
      ((est n p j h).2 _ (hs i) ((div_lt_iff₀ (mul_pos k hr)).mp t).le)
  have same i := ((tf i).simmers (hs i)).balanced.fixed (tf i).balanced
  have a := area_pos R
  refine ⟨same, ?_, ?_⟩
  · intro z
    have upper := vanish.div_const (R.g.area.real Set.univ)
    rw [zero_div] at upper
    refine squeeze_zero' (gr.mono fun _ h => div_nonneg (sq_nonneg _) (le_of_lt h)) ?_ upper
    refine gr.mono fun i h => (le_div_iff₀ a).mpr ?_
    rw [div_mul_eq_mul_div, ← d₂_sq_const _ (coast R).reg.surj (fun x => same i x z)]
    exact div_le_div_of_nonneg_right (le_max_left ..) h.le
  · exact squeeze_zero' (gr.mono fun i h => div_nonneg
      (mul_nonneg (hs i) measureReal_nonneg) (le_of_lt h))
      (gr.mono fun _ h => div_le_div_of_nonneg_right (le_max_right ..) (le_of_lt h))
      vanish

end Steam
end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
