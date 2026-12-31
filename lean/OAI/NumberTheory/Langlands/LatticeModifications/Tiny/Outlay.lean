module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Cashbox
import OAI.NumberTheory.Langlands.FareUtil
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.DG.TwHull
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# The vanishing cost test

For prints in the same mint, compare fares along a natural monic.
We need only the monic on sufficiently high vertices (individually
per seed; threshold and domain fixed down to tiny aperture).

1. Lift it to a map of packs by quiet full faithfulness.
2. Therefore a *single* cone measures costs on every vertex and
   object.
3. Vanishing length gap at vertices implies the mass of that cone
   vanishes in the limit. First by probe funding on a fixed high
   box for each seed, then by generators.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Langlands

open Rees Langlands.DG _root_.CategoryTheory _root_.Filter Topology
open scoped Langlands.Ac

set_option autoImplicit false

variable {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S]
    {ι : Type} {d : ι → ℕ} {H : Heart}
    {u : S → Probe.Line ℚ d → Prop}

variable {T : Type} {l : Filter T}

open CategoryTheory.Limits

private theorem frugal {D : DGCat.{0}} [Stable D] (P : Price D.triCat)
    (F : T → Enh (cpx S) D) :
    (cpx S).triCat.Stable
      (fun b => Tendsto (fun t => P.mass ((F t).h.obj b)) l (𝓝 0)) where
  zero := tendsto_const_nhds.congr fun t =>
    (P.mass_of_isZero ((F t).h.map_isZero (isZero_zero _))).symm
  left h x y := squeeze_zero (fun _ => P.mass_nonneg _)
    (fun t => P.mass_triangle_left (h.map (F t).exact)) (by simpa using x.add y)
  mid h x y := squeeze_zero (fun _ => P.mass_nonneg _)
    (fun t => P.mass_triangle (h.map (F t).exact)) (by simpa using x.add y)
  right h x y := squeeze_zero (fun _ => P.mass_nonneg _)
    (fun t => P.mass_triangle_right (h.map (F t).exact)) (by simpa using x.add y)

private theorem fare_steady {C : TriCat.{0}} (P : Price C)
    {X Y : T → C} (f : ∀ t, X t ⟶ Y t)
    (q : Tendsto (fun t => P.cost (f t)) l (𝓝 0))
    {b : Lab.Fare} (h : Tendsto (fun t => P.fare (X t)) l (𝓝 b)) :
    Tendsto (fun t => P.fare (Y t)) l (𝓝 b) := by
  have go {E : Type} [NormedAddCommGroup E]
      {x y : T → E} {e : E} (g : Tendsto x l (𝓝 e))
      (k : ∀ t, ‖y t - x t‖ ≤ P.cost (f t)) :
      Tendsto y l (𝓝 e) := by simpa using (squeeze_zero_norm k q).add g
  exact Lab.Fare.tendsto_mk
    (go h.fare_m fun t => P.abs_mass_sub_le_cost (f t))
    (go h.fare_Z fun t => P.norm_Z_sub_le_cost (f t))
    (fun p => go (h.fare_r p) fun t => P.abs_r_sub_le_cost p (f t))

private theorem cost_mint {A : Mint H} (a : A.Good 1) {X Y : H.C} {f : Mor X Y}
    (m : f.Monic) :
    A.metal.price.cost (A.up.map f) = len H.C Y - len H.C X := by
  have s : ShortExactA f f.range.proj := {
    monic := m
    exact := f.exact_range
    epic := f.range.proj_epic
  }
  have h := A.metal.price.cost_eq (Cuts.shortExact_iff.mp (a.exact s))
  rw [a.mass, one_mul] at h
  rw [(len H.C).add s, add_sub_cancel_left]
  exact h

-- Faster unification of enhanced pack and vertex components
set_option backward.isDefEq.lazyProjDelta false

private lemma cost_square {C : TriCat.{0}} (P : Price C) {X X' Y Y' : C}
    (f : X ⟶ Y) (g : X' ⟶ Y') (i : X ≅ X') (j : Y ≅ Y')
    (h : f = i.hom ≫ g ≫ j.inv) :
    P.cost f = P.cost g := by
  rw [h, P.cost_iso_comp,P.cost_comp_iso]

variable [Fintype ι] [Probe.PricingAPI] [Probe.FundingAPI]

private theorem box_recovery {M : Metal} (m : M.Good)
    {z} (hz : z ∈ Probe.upper)
    (X : T → (M.probe d).Obj)
    (h : ∀ᶠ v in atTop, Tendsto
      (fun t => M.price.mass ((Probe.tests ℚ d M.C v).obj (X t))) l (𝓝 0)) :
    Tendsto (fun t => (M.tariff m d z).mass (X t)) l (𝓝 0) := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  let x := fun i => (b i : ℝ) + 1
  have fund := Probe.funded d ⟨M.price, m.complete⟩ hz
  let pts := (Probe.gauge d).tests z x 1 1
  let f := fun v t => M.price.mass ((Probe.tests ℚ d M.C v).obj (X t))
  let e := fun t => ∑ v ∈ pts, f v t
  have fn (v t) : 0 ≤ f v t := M.price.mass_nonneg _
  have en (t) : 0 ≤ e t := Finset.sum_nonneg (fun _ _ => fn _ _)
  have high (v) (hv : v ∈ pts) : b ≤ v := by
    intro i
    have a := (abs_lt.mp (fund.near x one_pos one_pos v hv i)).1
    dsimp [x] at a
    exact_mod_cast (show (b i:ℝ) ≤ v i by linarith)
  have el : Tendsto e l (𝓝 0) := by
    simpa using tendsto_finsetSum pts (fun v hv => hb v (high v hv))
  refine squeeze_zero (fun t => Price.mass_nonneg _ _)
    (g := fun t => (Probe.gauge d).recover z x 1 1 * e t)
    (fun t => ?_) (by simpa using el.const_mul _)
  let V := M.tariff m d z
  obtain ⟨_,c,_,low⟩ := V.bounded (X t)
  have k := fund.recover_lower x one_pos one_pos (X t)
    (c + (Probe.left d z x + 1)) (en t) (fun v hv =>
      (M.price.mass_lower_le ..).trans
      (Finset.single_le_sum (f := fun u => f u t) (fun _ _ => fn _ _) hv))
  rw [add_sub_cancel_right, V.mass_lower_low low] at k
  exact k

omit [Fintype ι] [Probe.PricingAPI] [Probe.FundingAPI] in
private theorem liftable [MoritaLaw] {A : Mint H} (a : A.Good 1)
    (room : (Probe.spec ℚ d).curtain.Room u)
    {s t : Pad u ⥤ H.C} {X Y}
    (x : Printed A s X) (y : Printed A t Y)
    (arrow : s ⟶ t) (monic : ∀ i, Mor.Monic (arrow.app i)) :
    ∃ f : X ⟶ Y, ∀ i : Pad u,
      A.metal.price.cost (atV (atV f ((cpx.ι _).obj i.s))
        ((Probe.spec ℚ d).curtain.vertex i.x)) =
        len H.C (t.obj i) - len H.C (s.obj i) := by
  obtain ⟨p⟩ := x
  obtain ⟨q⟩ := y
  have k : Quiet (stalls u X) (stalls u Y) :=
    (sotto A s t).of_iso p.symm q.symm
  have ff : QuietFF ((seating u).glance A.metal.C) :=
    room.quietFF.comp (atGens _) fun _ _ q => atGens_quietFF (room.quiet q)
  obtain ⟨f,e⟩ := (ff k).2 (p.hom ≫ Functor.whiskerRight arrow A.up ≫ q.inv)
  refine ⟨f,fun i => ?_⟩
  have eq := NatTrans.congr_app e i
  rw [Aisle.glance_app, NatTrans.comp_app, NatTrans.comp_app,
    Functor.whiskerRight_app] at eq
  exact (cost_square _ _ (A.up.map (arrow.app i)) (p.app i) (q.app i) eq).trans
    (cost_mint a (monic i))

section

variable {M : Metal} {X Y : Show S M d}

private abbrev column (f : X ⟶ Y) : Show S M d :=
  (cpx S ⇉ M.probe d).triCat.coneObj f

omit [Fintype ι] [Probe.PricingAPI] [Probe.FundingAPI] in
private theorem cost_column (f : X ⟶ Y) (b)
    (P : Price (M.probe d).triCat) :
    P.cost (atV f b) = P.mass ((column f).ob b) :=
  P.mass_iso ((vert _ b).exact.coneObj f).some

omit [Fintype ι] [Probe.PricingAPI] [Probe.FundingAPI] in
private theorem cost_corner (f : X ⟶ Y) (b) (i) :
    M.price.cost (atV (atV f b) i) = M.price.mass (((column f).ob b).ob i) :=
  M.price.mass_iso (((vert _ b).exact.comp (vert _ i).exact).coneObj f).some

end

theorem vanishing [MoritaLaw]
    {A : Mint H} (a : A.Good 1)
    (room : (Probe.spec ℚ d).curtain.Room u)
    (high : ∀ e, ∀ᶠ v in atTop, u e (Probe.bundle d v))
    {s r : T → Pad u ⥤ H.C}
    {X Y : T → Show S A.metal d}
    (x : ∀ t, Printed A (s t) (X t)) (y : ∀ t, Printed A (r t) (Y t))
    (arrow : ∀ t, s t ⟶ r t)
    (monic : ∀ t i, Mor.Monic ((arrow t).app i))
    (loss : ∀ i, Tendsto
      (fun t => len H.C ((r t).obj i) - len H.C ((s t).obj i)) l (𝓝 0))
    {z} (hz : z ∈ Probe.upper) {b c}
    (base : Tendsto (fun t => tuition a.metal (X t) z b) l (𝓝 c)) :
    Tendsto (fun t => tuition a.metal (Y t) z b) l (𝓝 c) := by
  choose f hf using fun t => liftable a room (x t) (y t) (arrow t) (monic t)
  let P := A.metal.tariff a.metal d z
  refine fare_steady P (fun t => atV (f t) b) ?_ base
  simp only [cost_column]
  have gen : (cpx S).Generates (cpx.ι _).obj := tw.ι_gen _
  refine gen (frugal P (l := l) (fun t => column (f t))) (fun e => ?_) b
  refine box_recovery a.metal hz (fun t => ((column (f t)).ob ((cpx.ι _).obj e))) ?_
  filter_upwards [high e] with v hv
  let i : Pad u := ⟨e, Probe.bundle d v, hv⟩
  exact (loss i).congr fun t => (hf t i).symm.trans (cost_corner ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
