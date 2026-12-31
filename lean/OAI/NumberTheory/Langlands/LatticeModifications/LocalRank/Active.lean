module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Coupons
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.CommonCoupon
import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Preparation
import OAI.NumberTheory.Langlands.LatticeModifications.ExchangeStation
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll
import OAI.NumberTheory.Langlands.LatticeModifications.SimplexBasic

/-!
# Use an ordinary coupon on the fastest chip

The song on this chip makes no reference to the other reading; we
just need to *extend* each point to a crossing, with no restriction
on reduction in that other reading.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
open Filter FieldSetup Scope
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {r : Station I l y}
    {A : Badges} {b : Bouquet r}
    [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}

omit [GenericKit] in
private lemma active_song {q : l.Quake} (s : Bool) (x : q.Pair) :
    ((together x s).site s).songs = (x.site s).songs :=
  solo_songs (x.site s)

lemma active_coupon (cc : CommonCoupon f l) (ne : Nonempty f.Single)
    (op : ∀ (y : S.QuakeShape) s, IsOpen {t | Ordered p y s t})
    (w : Template S p) :
    ∃ j > (0 : ℝ),
    ∀ {y : ℕ → S.QuakeShape} {I : Type} {r : Station I l y} {U : UFrame I}
      {A : Badges}, r.Valid U A →
    ∀ {k : ℕ} {b : Bunch r k}, b.Ready U A → b.Separated U → b.Fits U w →
    ∀ {u a h c}, 0 < u → 0 < a → a < h → h < c → c < j * (r.x b.lead).width →
    ∀ ν ∈ Set.Ioo 0 1, ∃ cost, ∀ᶠ i in U.f,
      ∃ array : Finset ((r.v i).quake k).Pair,
        (∀ x ∈ array, x ∈ b.room u i) ∧
        ∀ e : f.Single, r.InkInput e.D (f.gears S.chassis) ⊤ b.lead i array (u*h) (u*c) cost
          ((u * (c-h)) * (ν * b.area * simplexVol b.z a)) := by
  obtain ⟨T,hT,sub,Tord⟩ := exists_compact_between w.compact (op _ _) w.ordered
  obtain ⟨n,prep⟩ := prepare l w.tier w.masks
  obtain ⟨H,hH,coupon⟩ := cc ne (w.shape.solo w.side) rfl w.side hT
    (fun _ h => Tord h) w.margin w.margin_pos w.top n
  obtain ⟨τ,_,prep⟩ := prep H hH
  obtain ⟨j,hj,coupon⟩ := coupon (τ := τ)
  refine ⟨j,hj, ?_⟩
  intro y I r U A rv k b hb hs fit
  have mem := (Badges.mem_atSlot.mp hb.fast.1).1
  have Tmem := sub fit.clocks
  rw [← fit.side, ← fit.shape] at coupon
  intro u a h c hu ha hah hc cj ν hv
  obtain ⟨μ,hμ,μ1⟩ := exists_between hv.2
  have μpos := hv.1.trans hμ
  obtain ⟨mask,V,hV,large,witness⟩ := prep fit.tier hs fit.masks μ1
  obtain ⟨cost,-,coupon⟩ := coupon (r.x b.lead) b.z fit.margin fit.top ha hah hc cj
    (sub_pos.mpr ((div_lt_one μpos).mpr hμ))
  let area := ∑ x, (Offset.Haar S.n F S.b).real (mask x)
  let B := |r.s0.score b.lead| + 1
  have tm : Tendsto (fun i => r.micro i b.lead) U.f (comap Micro.M atTop) :=
    tendsto_comap_iff.mpr (rv.flight.big _ mem)
  refine ⟨cost*area, ?_⟩
  filter_upwards [tm.eventually (coupon mask V hV B), witness, rv.toll hb.fast.slot,
    rv.s.side _ mem, (rv.s.color _ mem).eventually (mem_interior_iff_mem_nhds.mp Tmem),
    (rv.s.score _ mem).abs.eventually (ge_mem_nhds (lt_add_one _))]
    with i coupon witness toll side tT score
  obtain ⟨P,eq,snug,apart,hP⟩ := witness
  obtain ⟨array,hroom,hcard,hgap⟩ := coupon (q := ((r.v i).quake k).solo b.side) rfl
    P eq snug apart _ tT _ score u hu
  choose extend hext using together_surjective toll.complete b.side
  change ∀ x, together (extend x) b.side = x at hext
  classical
  refine ⟨array.image extend, ?_, ?_⟩
  · intro x' hx'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨p,hp⟩ := hroom x hx
    exact hP _ p _ (by rw [hext]; exact hp)
  have song x : ((extend x).site ((r.s i).side b.lead.col)).songs = (x.site b.side).songs := by
    rw [side]
    change ((extend x).site b.side).songs = _
    rw [← active_song,hext]
  have area_eq : ∑ i, (P i).area = area := by simp only [SeedPatch.area,eq,area]
  intro e
  refine ⟨(Nat.cast_le.mpr Finset.card_image_le).trans ?_, ?_⟩
  · rw [area_eq, ← mul_assoc] at hcard
    exact hcard
  · simp only [Finset.sup_image,Function.comp_def,song,
      show (⊤ : Reserve).bits b.lead = full from rfl]
    refine le_trans ?_ (hgap e)
    rw [area_eq, sub_sub_cancel]
    have w : ν * b.area ≤ (ν/μ)*area := by
      calc
        _ = (ν/μ) * (μ*b.area) := by rw [← mul_assoc, div_mul_cancel₀ _ μpos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left large (div_nonneg hv.1.le μpos.le)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right w (simplexVol_nonneg hb.depths.pos a))
      (mul_nonneg hu.le (sub_nonneg.mpr hc.le)))
      (mul_nonneg (TrimBits.quota_pos ..).le (Gears.seedDensity_pos ..).le)).trans ?_
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
