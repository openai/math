module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.VaryingTemplates
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdRealization
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.UpperEstimate
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FiniteComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.CyclicSectors
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdSwitches

/-!
# Realization

SectorLimitLaws gives all the simultaneous tests. Unpack in the
voyager's coordinates. For the global cold cloud, the choices
of Scope and sightlines can be made independently at each
outer index.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open SectorLimits ExactCosts Arith
open OAI.NumberTheory.Transcendence.Schanuel Presentation ThermalPrice Filter Topology

variable {ι : Type} {m : ValuedScale ι}
variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {S : Set RPlace}

namespace VaryingSectorChoice

variable {D : ι → Roof K S}

lemma exists_casting (ice : ∀ i, Panorama (D i)) (m : ValuedScale ι) (e : ι → EvaluationWindow K) :
    Nonempty (VaryingSectorChoice m D e) := by
  choose p hp using show ∀ i, ∃ z : Scope (D i) (e i), ∀ j, (z.spark j).val ≤ m.step i by
    intro i
    obtain ⟨d⟩ := (ice i).scope (e i)
    let ok j := (d.spark j).val ≤ m.step i
    have h : ∀ᶠ j in d.U, ok j := d.dying.eventually (ge_mem_nhds (m.step_pos i))
    classical
    obtain ⟨a,ha⟩ := h.exists
    let f j := if ok j then j else a
    have hf : Tendsto f d.U d.U := tendsto_id.congr' (h.mono fun _ kj => (ite_eq_left kj).symm)
    exact ⟨⟨_,d.U,d.spark ∘ f,fun j => d.sample (f j),d.dying.comp hf,
      fun _ => d.inside _,fun _ => d.legal _,fun _ w => hf.eventually (d.retains _ w)⟩,
      fun j => show ok (f j) by unfold f; split <;> assumption⟩
  exact ⟨p,hp⟩

variable {e : ι → EvaluationWindow K} (ice : ∀ i, Panorama (D i)) (c : VaryingSectorChoice m D e)
    (d : ι → Side)

include ice

lemma melts (σ) (routes : ∀ i j, Route (D i).bench (((c.pick i).sample j).1) (σ ⟨i,j⟩)) :
    (c.bank d).FullPriceConvergence (profiles D) (fun i => (D i).bench.incl.fieldRange) σ := by
  intro i X _ _ g hg s hs l
  obtain ⟨T,hT⟩ : ∃ T : Matrix X g.portLayout.port K, T.map (D i).bench.incl = g.mat := by
    choose T hT using hg
    exact ⟨Matrix.of T,Matrix.ext hT⟩
  have surj : Function.Surjective T.mulVec :=
    (Matrix.surjective_mulVec_map_iff ..).mp (hT.symm ▸ g.surj :
      Function.Surjective (T.map (D i).bench.incl).mulVec)
  classical
  have f := (ice i).volumes _ T
    (Matrix.mulVec_surjective_iff_exists_right_inverse.mp surj)
    (fun z => s z.2) ⟨fun _ => 0,s,hs,fun _ _ => (zero_add _).symm⟩ l
  rw [Gen.coldVolume, ite_eq_left (by infer_instance), ← hT]
  refine (f.tracks.simultaneous (c.pick i)).congr fun j => ?_
  rw [Gen.vol,hotVol]
  refine iInf_congr fun h => ?_
  rw [Gen.fee, Gen.face_eq]
  unfold hotHeight SectorLimits.ask
  rw [show ((c.pick i).sample j).1 ∘ vec T =
    vec (voyage (σ ⟨i,j⟩) ⟨g,0⟩).gen.mat by
      ext ⟨x,y⟩
      change _ = σ _ (g.mat x y)
      rw [← hT,Matrix.map_apply,routes]; rfl]
  rfl

lemma rats : (c.bank d).FullPriceConvergence (profiles D) (fun _ => ⊥) (fun _ => .id _) := by
  have w (p : Σ i, (c.bank d).J i) := (ways (D p.1).bench).route (((c.pick p.1).sample p.2).1)
  choose σ h using w
  exact (c.melts ice d σ (fun _ _ => h _)).rat

lemma frozen : c.Frozen d where
  melts σ h := (melts ice c d σ h).atSide _
  snowy := ⟨fun i => (D i).bench.tight,fun i => (D i).bench.conic,(rats ice c d).atSide _⟩
  ceiling :=
    Eventually.of_forall fun p =>
      ⟨_,Cool.of_supported ((c.pick p.1).legal p.2),Mount.std.agrees _⟩

end VaryingSectorChoice

namespace SectorChoice
variable {D : Roof K S}

lemma exists_casting (ice : Panorama D) (m : ValuedScale ι) (e : ι → EvaluationWindow K) :
    Nonempty (SectorChoice m D e) := by
  obtain ⟨⟨p,h⟩⟩ := VaryingSectorChoice.exists_casting (D := fun _ => D) (fun _ => ice) m e
  exact ⟨p,h⟩

variable {e : ι → EvaluationWindow K}

@[implicit_reducible]
def V (c : SectorChoice m D e) : VaryingSectorChoice m (fun _ => D) e := ⟨c.pick,c.le⟩

lemma frozen (ice : Panorama D) (c : SectorChoice m D e) (d : ι → Side) : c.Frozen d where
  melts := c.V.melts (fun _ => ice) d
  snowy := ⟨D.bench.tight,D.bench.conic,c.V.rats (fun _ => ice) d⟩
  ceiling := (c.V.frozen (fun _ => ice) d).ceiling

end SectorChoice

lemma exists_snowbank (ice : SectorLimitLaws) (m : ValuedScale ι) (D : ι → Roof K S) (d : ι → Side) :
    ∃ b : ColdModel m, b.side = d ∧ b.RealizesProfiles (profiles D) := by
  obtain ⟨c⟩ := VaryingSectorChoice.exists_casting (fun i => ice.panorama (D i)) m (fun _ => EvaluationWindow.full K)
  exact ⟨c.bank d,rfl,(c.frozen (fun _ => ice.panorama _) d).snowy⟩

lemma ColdModel.VaryingPriceConvergence.sheets [Hot] [PresentationLaws] {b : ColdModel m} {z R σ} (h : b.VaryingPriceConvergence z R σ) :
    VaryingVolumeLaws b z R σ where
  volume _ := h.vol_showAt
  switch _ _ hx hy a s := h.join_showAt hx hy a s.tends
  inner i _ _ _ _ _ hp hq := h.bid i hp hq

theorem ColdModelExistence.of_prerequisites [PresentationLaws]
    (ice : SectorLimitLaws) (drift : ColdWireLaws) :
    ColdModelExistence where
  route B := (FlagTests.ways B).route
  coldPrices := ice
  casting m D e :=
    ⟨SectorChoice.exists_casting (ice.panorama D) m e,SectorChoice.frozen (ice.panorama D)⟩
  wire := drift
  switch h :=
    { volume := h.V.sheets.volume
      switch := h.V.sheets.switch
      inner := fun i _ _ _ _ _ hp hq => h.bid i hp hq }
  quotations C :=
    { volume := Track.vol_lat C
      switch := fun _ _ b s => b.vol_bid C s.tends
      shift := fun x s => Track.lat_shift _ x s.tends }
  pay := ticker_mat

/-- Closing out comparison via the sector formula. -/
theorem Slate.of_prerequisites : Slate where
  upper := by
    intro _ t P X _ _ L u hu s hs d hd hn hv b h
    let o : Wheel := ⟨.frost .full,t,P,by constructor⟩
    have lace : SectorLimits.Laced o.fire o.t L s d := ⟨hd,fun i => by
      rw [← hv, mul_div_cancel_left₀ _ o.t_pos.ne',
        Real.exp_log (o.v.pos_iff.mpr (hn i))]⟩
    rw [mul_comm]
    exact (lacquer o hs lace hu b).mpr h

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
