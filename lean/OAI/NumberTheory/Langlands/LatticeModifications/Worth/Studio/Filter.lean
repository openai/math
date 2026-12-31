module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Studio.Limit
import OAI.NumberTheory.Langlands.LatticeModifications.Bound

/-!
# Finite-test packet

Uniformity in the Era at bounded palette widths.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter _root_.Topology Set PIT Custodian Supply Wall Pillar

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {s : Spire l}
  {u : EaglePath s} {Ω : Mask S}
  {K : LabelKit} {R : RateAtlas K}
  {I : Type} {M : Machine I} {lm : Lamps M} {h : Holders lm} {b : Books h.gears}
  {H : Fleet R p} {t : Terrain l y}

namespace Studio
variable [Vent]
  {σ : Summit u Ω} {k : Crown u.D}
  {P : Parade H t b} {r : PIT.Station I} {D : Deck r.U}
  {paint : Paint S r} {z : Booklet h b s.Pair}
  (st : Studio σ k P r D paint z)

variable [Roofs]
  {m : σ.F.I} {n : ℕ} {j : ℝ} {d : (σ.hall m).Fees} {f : σ.O.Fee}

open Airspace Campaign
variable {a : Mask S} {L : u.air.ScopeGlass Ω}

def Small (g : s.Pair → ℝ) : Prop := 0 ≤ g ∧ ∃ H, ∀ x, g x ≤ H

omit [GenericKit] [VelocityKit] [Serre.Available] [Vent] [Roofs] in
lemma Small.sup {g g' : s.Pair → ℝ} (h : Small g) (h' : Small g') :
    Small (g ⊔ g') :=
  let ⟨h,H,hH⟩ := h
  let ⟨_,H',hH'⟩ := h'
  ⟨h.trans le_sup_left, max H H',fun x => max_le_max (hH x) (hH' x)⟩

omit [GenericKit] [VelocityKit] [Serre.Available] [Vent] [Roofs] in
lemma Small.add {g g' : s.Pair → ℝ} (h : Small g) (h' : Small g') :
    Small (g + g') :=
  let ⟨h,H,hH⟩ := h
  let ⟨h',H',hH'⟩ := h'
  ⟨add_nonneg h h', H + H',fun x => add_le_add (hH x) (hH' x)⟩

include st
omit [Roofs] in
lemma affordable {g : s.Pair → ℝ} (hg : Small g) :
    ∀ᶠ i in r.U.f, ∀ A, ok r D i A → (reg D z i A).crate.Room g :=
  let ⟨h,H,b⟩ := hg
  (st.deep (le_max_left 0 H)).mono fun _ e A ok =>
    ⟨h, _, e A ok, fun x => le_max_of_le_right (b x)⟩

/-- Can recover c after issuing strips (meeting further purity
requests). -/
def Scan (_st : Studio σ k P r D paint z) (a : Mask S) (c : s.Pair → ℝ) : Prop :=
  ∃ post : u.air.Quote Ω,
    u.air.CanAlign σ.hΩ (Ω ⊓ a) (fun L => ReadsStrip L (Ω ⊓ a) post c) ∧
    ∀ (C : ℝ) (ε : ℝ), 0 < ε →
      ∀ {good}, u.air.CanAlign σ.hΩ (Ω ⊓ a) good →
      ∃ L, good L ∧ ∀ g : s.Pair → ℝ, Small g →
        (∀ b ∈ L.watch, ∀ y ∈ u.air.strip b L.R, c y ≤ g y) →
        ∀ᶠ i in r.U.f, ∀ A, ok r D i A → ‖r.here A.width‖ ≤ C →
          (reg D z i A).gain g (g ⊔ c) ≤ ε

omit st [GenericKit] [VelocityKit] [Serre.Available] [Vent] [Roofs] in
private lemma tolerance (R : ℝ) {ε : ℝ} (pe : 0 < ε) :
    ∃ δ > 0, δ * R + δ ≤ ε := by
  have t : Continuous (fun δ : ℝ => δ * R + δ) := by fun_prop
  exact (eventually_mem_nhdsWithin.and
    (t.continuousWithinAt (s := Ioi 0) (x := 0) |>.eventually
      (ge_mem_nhds (by simpa)))).exists

variable [Campaign.HaveLandings] [VentLaw]

lemma scans (pj : 0 < j) (mem : f ∈ σ.O.costs) :
    ∀ᶠ x in (atTop : Filter ℕ) ×ˢ 𝓝 j,
      ∀ a, st.Scan a (σ.ticket x.1 x.2 f a) := by
  obtain ⟨m,d,rep,tell⟩ := st.deals.detector mem
  filter_upwards [st.pearls pj mem] with x issue a
  have c := issue m d rep
  have read := c.radiant.toCard.moor (k := Ω ⊓ a) (j := x.2) c.inks
  refine ⟨_,read,?_⟩
  intro C ε pe good align
  obtain ⟨R,bound⟩ := t.sched.bound_harvest r.F C
  obtain ⟨δ,pd,slack⟩ := tolerance R pe
  obtain ⟨X,size⟩ := ((isCompact_closedBall (0 : r.F → ℝ) C).image
    ((paint.continuous_of_finiteDimensional.comp
      (continuous_id.prodMk (continuous_const (y := x.2)))).norm)).bddAbove
  obtain ⟨G,_,cost,deal⟩ := tell X
  obtain ⟨_,b⟩ := deal a
  obtain ⟨L,μ,⟨ok,pub⟩,neon⟩ := Desk.spot (b.trades c.late one_pos one_pos)
    (fun _ hk => hk.1)
    c.radiant.toBeacon (align.and read) pd
    (mul_pos c.pos (c.radiant.valid.depth_pos _)).le st.L.gap (1 / u.air.shape.duo.dim.factorial)
  refine ⟨L,ok,fun g hg pay => ?_⟩
  have hs : Small (σ.ticket x.1 x.2 f a) :=
    ⟨fun _ => (c.range ..).1,_,fun _ => (c.range ..).2⟩
  filter_upwards [st.passengers,st.affordable hg,st.room c a,st.affordable (hg.sup hs)]
    with i h lo hi both A ok hc
  refine (st.recovers (h A ok) c (cost _ (size ⟨r.here A.width, ?_, rfl⟩))
    pub neon (lo _ ok) (hi _ ok) (both _ ok) pay).trans (le_trans ?_ slack)
  · simpa [Metric.mem_closedBall] using hc
  · gcongr
    exact bound A ok.face ok.slots hc

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications.Worth
