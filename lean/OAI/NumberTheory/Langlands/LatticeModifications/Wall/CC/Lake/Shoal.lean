module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Shard
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Bridge.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hugs

/-!
# Clinging using the two gates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} (X : D.PeakBody f) {A B : R.Alg}

namespace Lake

open Deck
open scoped OnPeak
variable {X} (b : Bridge X) {e : Season f F}

private def dilute (p : (A ⟶ F.ring) → Prop) : Ideal A where
  carrier := {x | ∃ c : ℝ, c < 1 ∧ ∀ g, p g → ‖(g x : unitBall F.K)‖ ≤ c}
  zero_mem' := ⟨0,zero_lt_one,fun g _ => by erw [g.hom.map_zero,norm_zero]⟩
  add_mem' := by
    rintro x y ⟨c,h,k⟩ ⟨d,h',k'⟩
    refine ⟨_,max_lt h h',fun g m => ?_⟩
    erw [g.hom.map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max (k g m) (k' g m))
  smul_mem' := by
    rintro a x ⟨c,h,k⟩
    refine ⟨_,h,fun g m => ?_⟩
    erw [smul_eq_mul,g.hom.map_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (g a).2).trans (k g m)

open Filter Topology
private lemma diluteRad (p : (A ⟶ F.ring) → Prop) : (dilute p).IsRadical := by
  rintro x ⟨n,c,h,k⟩
  obtain ⟨z,hz,h0,hc⟩ : ∃ z : ℝ, z < 1 ∧ 0 < z ∧ c < z ^ n := by
    exact (eventually_mem_nhdsWithin.and
      (show ∀ᶠ z in 𝓝[<] (1:ℝ), 0 < z ∧ c < z^n from
        ((eventually_gt_nhds zero_lt_one).and
          ((continuous_id.pow n).continuousAt.eventually (eventually_gt_nhds
            (by simpa using h)))).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨z,hz,fun g m => le_of_not_gt (fun gt => ?_)⟩
  have e := k g m
  erw [map_pow g.hom,norm_pow] at e
  exact hc.not_ge ((pow_le_pow_left₀ h0.le gt.le n).trans e)

open PrimeSpectrum

variable [PlayAPI R] (h : e.Active D.T D.N)

/-- Cheap locations on the deck. -/
def shoal (Φ : VDivR X.farm.param) (δ : ℝ) : Set (b.deck.space F.ring) :=
  {y | ∃ d, ∃ (a : Cradle e), (b.play h).pt d a.x a.vec = y ∧
    e.shortfall a.site ≤ 3 * e.radius / 4 ∧ δ ≤ X.dome.survey e d a.site Φ}

variable [ChartDimAPI R.k] (w : Floe X)

omit [PlayAPI R] in
private lemma glass (s : X.farm.special.gd.Pixel)
    (y : Y X A) (p) (m : point ((proj X).app y) p ∈ ptMap X.farm.spIncl '' s.set)
    (v : ∀ r, CC.proj _ ((vec X).app y r) ∈ p.asIdeal) :
    point y p ∈ ptMap (melt X) '' (shard b w s).set := by
  obtain ⟨B,_,φ,q,bot,_,rfl⟩ := perfectPoint (R:=R) p
  let z := (Y X).map φ y
  obtain ⟨u,mu,e⟩ := m
  have eq : ptMap X.farm.spIncl u = point ((proj X).app z) q := by
    rw [(proj X).naturality,point_map]; exact e
  have ht : temp X ((proj X).app z) = 0 := by
    by_contra ne
    have hp : ptMap X.farm.spIncl u ∈ airspace X :=
      eq.symm ▸ (generic_point _ _).mpr (fun k => ne (proj_inj ((bot.le k : CC.proj _ _ = 0).trans
        (map_zero _).symm)))
    cases u with | point A x p =>
      have n := (generic_point (temp X (X.farm.spIncl.app x)) p).mp hp
      rw [show temp X (X.farm.spIncl.app x) = 0 from x.property,map_zero] at n
      exact n (Ideal.zero_mem _)
  let x : X.farm.special.space B := ⟨_,ht⟩
  obtain rfl : u = point x q := w.closed.pt.injective eq
  rw [← point_map]
  refine ⟨_,⟨_,mu,rfl⟩, congrArg (point · q)
    (show (melt X).app (w.gp.app x) = z from Subtype.ext (Prod.ext rfl ?_))⟩
  funext r
  symm
  change (vec X).app z r = 0
  rw [(vec X).naturality]
  refine proj_inj ((proj_map φ ((vec X).app y r)).trans ?_)
  erw [map_zero]
  exact bot.le (v r)

lemma clings (s : X.farm.special.gd.Pixel)
    {Φ} (bound : VDivR.BoundedBy Φ (ptMap X.farm.spIncl '' s.set))
    {δ} (hd : 0 < δ) :
    b.deck.Clings (shoal b h Φ δ) (shard b w s) := by
  let Z := (proj X).app '' shoal b h Φ δ
  have hug : Hugs Z (ptMap X.farm.spIncl '' s.set) := by
    refine hugs bound hd ?_
    rintro _ ⟨_,⟨d,a,rfl,_,e⟩,rfl⟩
    rw [b.perch.survey h d a (b.perch.flew ..)] at e
    exact ⟨1,zero_lt_one,(b.perch.flew h d a.x a.vec).param h,by rw [one_mul]; exact e⟩
  intro A y g eq
  let test φ := (Y X).map φ y ∈ shoal b h Φ δ
  change g ∈ dilute test
  apply diluteRad
  rw [← vanishingIdeal_zeroLocus_eq_radical,mem_vanishingIdeal]
  intro p hp
  refine eq p (glass b w s y p ?_ ?_)
  · let x := (proj X).app y
    let U := point x ⁻¹' (ptMap X.farm.spIncl '' s.set)
    have c : IsClosed U :=
      (w.closed.pt.isClosedMap _ s.closed).preimage (continuous_point x)
    change p ∈ U
    rw [← c.closure_eq, ← zeroLocus_vanishingIdeal_eq_closure]
    intro r hr
    obtain ⟨d,k,a⟩ := hug x r ((mem_vanishingIdeal U r).mp hr)
    exact hp ⟨d,k,fun φ m => a φ ⟨_,m,(proj X).naturality ..⟩⟩
  · intro r
    have t := h.radius_pos
    have l : 0 < (f.depths (e.radius/4)).rung r := by
      rw [rung_time]
      have := f.W_pos
      have := weight_pos (f:=f) r
      positivity
    refine hp ⟨_,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr l), ?_⟩
    rintro φ ⟨d,a,eqy,low,-⟩
    have v : φ (CC.proj _ ((vec X).app y r)) = a.vec r := by
      erw [← proj_map, show R.line.map φ _ = (vec X).app ((Y X).map φ y) r by
        erw [(vec X).naturality]; rfl,← eqy]
      exact ((b.play h).arrived ..).vec r
    rw [v]
    obtain ⟨p⟩ := exists_pin h a.vec
    rw [short_eq h a p] at low
    exact (p.button_iff h (show e.radius/4 ≤ e.radius by linarith)).mpr
      (by linarith [p.stretches h]) r

end Lake
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
