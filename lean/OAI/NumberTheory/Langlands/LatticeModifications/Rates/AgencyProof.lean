module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Setup.CoatBoard
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Setup.VaultHigh
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.RawProof
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Solvent
import OAI.NumberTheory.Langlands.LatticeModifications.DeskAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.SparseGradeProof
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Pricing through the press
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Lab Bays

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {m : Micro} {B : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c}


open EN Real Compression _root_.Filter

variable {t : Tuner} {s : ℝ} {q : Setup A t h s}

variable [ShellAPI] [SpliceAPI] [ThermalAPI] [ThermalNaturalAPI]

namespace Setup

variable {v : Vocalist A p C}

lemma Screen.lit (hs : q.Screen v.choir) (M : q.Layout) : q.Lit v M := by
  intro a P F fit
  obtain ⟨m⟩ := mill hs.pre hs.fits
  obtain ⟨d⟩ := backdrop v.geo fit (m.routed fit.early F.early)
  refine ⟨d.glass (m.wire _ _),fit,hs.cool d (m.wire P.late F.late) a,?_,?_⟩
  · intro x hx T hT mime b hb z hz
    rw [sub_sub,add_comm]
    exact hs.priced m hb.valid fit.early fit.late hb.early hb.late hz d hT mime
  · intro i width
    refine ⟨d.note (P.coat i).t,_,_,?_,?_,?_,fun x hx => hs.free fit d i hx.2 width,
      fun _ _ _ rep => hs.alarm fit d i rep⟩
    · intro w
      symm
      refine d.views_tied _ (m.routed fit.late F.late) _ (fun b j k h => ?_)
      simp only [Pi.smul_apply, fit.tied i h]
    · intro j ne
      exact d.note_zero fun k => fit.isolated ne.symm k.prop
    · have eq : q.g.only none (P.coat i).t + q.g.only (some i) (P.coat i).t = (P.coat i).t := by
        ext j
        simp only [Pi.add_apply,Reel.Groups.only]
        cases h : q.g.group j with
        | none => simp
        | some k =>
          by_cases ne : i = k
          · simp [ne]
          · simp [fit.isolated ne h]
      have e := congrArg (q.salary v.geo) eq
      rw [map_add] at e
      change q.salary v.geo (P.coat i).t + (P.coat i).ell + 8*a.bend < _
      have : 8*a.bend + a.u / cap s / 4 < a.u / cap s / 2 := by
        growth unfold [Arcade.bend] [a.pos,a.riches]
      linarith only [e,this]

end Setup

variable [BT.AptAPI.{0}] [TangentAPI.{0,0}] [ResidueKit.{0}]

namespace Setup.Furnace

variable {b : ℝ} (f : q.Furnace b) {v : Vocalist A p C}

lemma sale (hv : v.Valid) (ht : v.tuner = t) (hc : v.Cal b)
    {a} (ha : f.layout.Fueled v a) :
    q.License a ∧ q.MixedPrice v.vox := by
  have := hv.scalar
  have lit := Screen.lit (v:=v) ⟨f.pre,f.fits,hv.choir⟩ f.layout
  have ok : (q.vault f.layout).Solvent v a :=
    (f.charged hv ht hc).heats.solvent ha
  exact ⟨lit.license ok (returns C) (sparseGrade hv.studio),lit.mixedPrice ok⟩

lemma ships : q.Shipped b f.layout := by
  intro p C _ _ _ _ _ _ _ _ v hv ht hc a ha
  have := hv.scalar
  exact (f.sale hv ht hc (Press.fueled _ hv ha)).1

end Setup.Furnace

lemma Preflight.agency (A : RateAtlas K) (hs : Preflight h t s) : HeatAgency A t h s where
  ship fit b := by
    obtain ⟨f⟩ := Setup.furnace hs fit b
    exact ⟨_,f.ships⟩
  week hf e := by
    subst t
    refine ⟨fun fit => (hs.toWarmup.strong fit).toReady,
      fun fit => (hs.toWarmup.strong fit).listens hf,?_⟩
    intro C _ _ _ _ _ _ _ D hD q fit
    obtain ⟨v,rfl,hv⟩ := hf.represented hD
    have := hv.scalar
    obtain ⟨f⟩ := Setup.furnace hs fit (cLen (v.geo.pull (A 1)) 1)
    obtain ⟨a,ha⟩ := f.layout.exists_fueled hv
    intro u H
    exact (f.sale hv (hf.consistent hD).tuner rfl ha).2

theorem agencyAPI [RipeAPI] [MixerAPI] [NarrowAPI] : AgencyAPI where
  law A t :=
    { raw := fun h => (stocked h t).mono fun _ hs => hs.rawAgency A
      heat := fun h => (preflight h t).mono fun _ hs => hs.agency A }

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
