module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pays
public import OAI.NumberTheory.Langlands.ScenePack
public import OAI.NumberTheory.Langlands.UFPanel
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.UltraCut
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.InPrint
import OAI.NumberTheory.Langlands.QuotesUtil

/-! # Packing light -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open DG Lab Probe _root_.CategoryTheory _root_.Filter Topology

variable {I σ : Type} {U : UFrame I}

namespace Metal

variable (U) (M : I → Metal) (d : σ → ℕ)

abbrev panel := (bup U M).panel ℚ d
abbrev project := (bup U M).project ℚ d (panel U M d)

variable {M d} [PricingAPI] [Fintype σ]

structure Compact [BUP.Law] [U.CI] (m : ∀ i, (M i).Good) (d : σ → ℕ)
    (w : σ → ℂ) : Prop where
  priced : (panel U M d).MatchesNow (fun i => (M i).tariff (m i) d w)
  shows : (project U M d).Shows priced.fare ((pack U M).tariff (pack_good m) d w) 1

end Metal

class PackLaw : Prop where
  initial : Price.InitialAPI
  pricing : PricingAPI
  ultra : BUP.Law
  book : BookLaw
  compact [PricingAPI] [BUP.Law] {I σ : Type} (U : UFrame I) [U.CI] [Fintype σ] {M : I → Metal}
    (m : ∀ i, (M i).Good) (d : σ → ℕ)
    {w : σ → ℂ} : w ∈ upper → Metal.Compact U m d w

  bulk {I σ : Type} (U : UFrame I) [U.CI] [Fintype σ] (M : I → Metal)
    (d : σ → ℕ) (x : ∀ i, ((M i).probe d).Obj) :
    (∀ᶠ v in atTop, (Metal.bup U M).Bulk (fun i => (x i).ob (corner d v))) →
      (Metal.panel U M d).Bulk x

attribute [instance 10] PackLaw.initial PackLaw.pricing PackLaw.ultra PackLaw.book

variable {M : I → Metal} {d : σ → ℕ}

namespace Light

section
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] (K : BUP U C)
  (j : ∀ i, Light (C i) (M i) d)

abbrev pack : Light K.cat (Metal.pack U M) d :=
  K.send (Metal.panel U M d) id j ≫ Metal.project U M d

abbrev Spin (J : Light K.cat (Metal.pack U M) d) :=
  K.ViaD (Metal.bup U M) _ id j J

end

variable {ι : Type} {L : Lab ι} [Fintype σ]

structure Marquee (B : Catalog U L) (j : ∀ i, Light (B.C i) (M i) d)
    (z : ι → ℂ) (w : σ → ℂ) (r : ℝ) : Prop where
  good : ∀ i, (M i).Good
  hz : z ∈ L.ctube
  hw : w ∈ upper
  pos : 0 < r
  scales : ∃ t : I → ℝ, Tendsto t U.f (𝓝 r) ∧
    ∀ᶠ i in U.f, Pays (B.A i) (j i) (B.path i z) w (t i * B.scale i)

namespace Marquee

open Langlands

variable {B : Catalog U L} {P : Press B.C} {b : ℕ}
  {j : ∀ i, Light (B.C i) (M i) d} {z : ι → ℂ} {w : σ → ℂ} {r : ℝ}
  (h : Marquee B j z w r)

theorem one (m : ∀ i, (M i).Good) (hz : z ∈ L.ctube) (hw : w ∈ upper)
    (p : ∀ᶠ i in U.f, Pays (B.A i) (j i) (B.path i z) w (B.scale i)) :
    Marquee B j z w 1 :=
  ⟨m,hz,hw,one_pos,_,tendsto_const_nhds,by simpa⟩

variable [PackLaw]

theorem compact [U.CI] : Metal.Compact U h.good d w :=
  PackLaw.compact _ _ _ h.hw

theorem fare_iff (x : ∀ i, (B.C i).Obj) (a : Fare) :
    Tendsto (fun i => ((M i).tariff (h.good i) d w).fare ((j i).obj (x i))) U.f (𝓝 (r • a))
      ↔ Tendsto (fun i => B.bid z i (x i)) U.f (𝓝 a) := by
  obtain ⟨t,ht,p⟩ := h.scales
  constructor
  · intro g
    have y := (ht.inv₀ h.pos.ne').smul g
    rw [inv_smul_smul₀ h.pos.ne'] at y
    refine y.congr' ?_
    filter_upwards [p, ht.eventually (lt_mem_nhds h.pos)] with i pi ti
    rw [pi.fare, mul_smul, inv_smul_smul₀ (ne_of_gt ti)]
    rfl
  · intro g
    refine (ht.smul g).congr' ?_
    filter_upwards [p] with i pi
    rw [pi.fare, mul_smul]
    rfl

variable (a : B.InPrint b P)
include a

theorem tariff_lim (x : (B.K P).pre.Obj) :
    Tendsto (fun i => ((M i).tariff (h.good i) d w).fare ((j i).obj (x.1 i)))
      U.f (𝓝 (r • (B.print P).P.fare z ((B.K P).ob x))) :=
  (h.fare_iff ..).mpr (a.fare h.hz x)

include h

theorem panel_bulk (x : (B.K P).pre.Obj) :
    (Metal.panel U M d).Bulk (fun i => (j i).obj (x.1 i)) := by
  have := a.stock.ci
  refine h.compact.priced.bulk.mpr ⟨?_,?_⟩
  · obtain ⟨c,hc⟩ := exists_gt (4 * (b : ℝ))
    obtain ⟨p,q,g⟩ := a.band x.2
    obtain ⟨t,-,s⟩ := h.scales
    refine ⟨p-c,q+c,?_⟩
    filter_upwards [g,s,a.stock.lot] with i gi si vi
    have u := (si.sends (h.good i) vi.bench (vi.safe.maps_closed h.hz)
      (B.M i).base_mem).strict hc
    exact ⟨u.high gi.1,u.low gi.2⟩
  · exact (h.tariff_lim a x).fare_m.isBoundedUnder_le

theorem admits : (B.K P).Admits (Metal.panel U M d) id j where
  bulk _ b := h.panel_bulk a ⟨_,b⟩
  neg x b n := by
    have := a.stock.ci
    let y : (B.K P).pre.Obj := ⟨x,b⟩
    refine (h.compact.priced.neg (h.panel_bulk a y)).mpr ?_
    have f := tendsto_nhds_unique (a.fare h.hz y).fare_m (a.toNeg h.hz b n)
    have t := (h.tariff_lim a y).fare_m
    rw [Fare.smul_m, f, mul_zero] at t
    exact t

theorem via :
    (B.K P).Via (Metal.panel U M d) id j ((B.K P).send (Metal.panel U M d) id j) := by
  have := a.stock.ci
  exact (h.admits a).via a.valid h.compact.priced.valid

theorem spin : Spin (B.K P) j (pack (B.K P) j) := by
  have := a.stock.ci
  have p := (Metal.matchesNow U M).projects h.compact.priced.valid
    (fun _ x => x) (fun _ _ x => x)
  have c := (h.via a).transD p
  simp only [id_eq, Category.comp_id] at c
  exact c

end Marquee

end Light

theorem _root_.OAI.NumberTheory.Langlands.BUP.MatchesNow.tendsto_fare
    {C : I → DGCat.{0}} [∀ i, Stable (C i)]
    {P : BUP.Prices C} {K : BUP U C} [BUP.Law] [U.CI] (m : K.MatchesNow P)
    (x : K.pre.Obj) :
    Tendsto (fun i => (P i).fare (x.1 i)) U.f (𝓝 (m.fare.fare (K.ob x))) :=
  Fare.tendsto_mk (m.mass_limit (m.aligned_now x))
    (m.Z_limit (m.aligned_now x)) (fun p => m.tendsto_r p x)

namespace Metal.Compact

variable [Fintype σ] [PackLaw] [U.CI]

theorem tendsto {m : ∀ i, (M i).Good} {w} (c : Compact U m d w)
    (y : (panel U M d).pre.Obj) :
    Tendsto (fun i => ((M i).tariff (m i) d w).fare (y.1 i)) U.f
      (𝓝 (((pack U M).tariff (pack_good m) d w).fare
        ((project U M d).obj ((panel U M d).ob y)))) := by
  rw [c.shows.fare, one_smul]
  exact c.priced.tendsto_fare y

end Metal.Compact

namespace Light.Marquee

variable {ι : Type} {L : Lab ι} [Fintype σ] [PackLaw]
  {B : Catalog U L} {P : Press B.C} {b : ℕ}
  {j : ∀ i, Light (B.C i) (M i) d} {z : ι → ℂ} {w : σ → ℂ} {r : ℝ}
  (h : Marquee B j z w r) (a : B.InPrint b P)

include h a

theorem bulk (hz : z ∈ L.tube) {x} (g : B.Band x)
    (p : (Metal.panel U M d).Bulk (fun i => (j i).obj (x i))) :
    P.Bulk x := by
  have := a.stock.ci
  suffices ∀ a, Tendsto (fun i => ((M i).tariff (h.good i) d w).fare ((j i).obj (x i)))
      U.f (𝓝 a) → P.Bulk x from this _ (h.compact.tendsto ⟨_,p⟩)
  intro v t
  refine a.of_band hz g (p := r⁻¹ • v) ((h.fare_iff ..).mp ?_)
  rwa [smul_inv_smul₀ h.pos.ne']

theorem pays :
    Pays (B.print P) (pack (B.K P) j) z w r where
  pos := h.pos
  fare m X := by
    have := a.stock.ci
    obtain ⟨x, ⟨e⟩⟩ := a.valid.exists_rep X
    let y : (Metal.panel U M d).pre.Obj := ⟨_,h.panel_bulk a x⟩
    let f := (B.K P).send (Metal.panel U M d) id j
    let g := Metal.project U M d
    have i : Nonempty ((pack (B.K P) j).obj X ≅ g.obj ((Metal.panel U M d).ob y)) :=
      ⟨(f.hComp g).app X ≪≫ g.h.mapIso
        (f.h.mapIso e.symm ≪≫ ((h.via a).obj x y (fun _ => ⟨.refl _⟩)).some)⟩
    rw [Price.fare_iso _ i.some, ← (B.print P).P.fare_iso z e]
    exact tendsto_nhds_unique (h.compact.tendsto y) (h.tariff_lim a x)

theorem glows (hz : z ∈ L.tube) :
    Glows (pack (B.K P) j) ((B.print P).P.price z) w r :=
  (h.pays a).glows a.bench hz

end Light.Marquee
end OAI.NumberTheory.Langlands.LatticeModifications
