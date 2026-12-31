module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Vigil.Record
import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Split.Vouches
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-! # Recording -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open Filter

namespace Vigil

set_option autoImplicit false

open Supply Custodian Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {sc : Script} {P : Plate l E sc}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

open PIT
open scoped _root_.Topology

variable [Serre.Available.{0}]

omit [GenericKit] in
private lemma limit (g : Fog I) {X} (S T : ∀ i, Sb (C := g.C i) (X i))
    {y} {f : Mor (g.fuse.obj X) y} (hf : f.IsIso)
    {z : ℝ} (nz : 0 ≤ z)
    (pay : g.ν ((f.push (g.fuse.cut S)).defect (f.push (g.fuse.cut T))) =
      ENNReal.ofReal z) :
    Tendsto (g.cost (fun i => (S i).defect (T i))) g.U.f (𝓝 z) := by
  let a : g.fuse.Seam X y := ⟨hf.iso⟩
  have s : a.Cut S (f.push (g.fuse.cut S)) := rfl
  have t : a.Cut T (f.push (g.fuse.cut T)) := rfl
  have e := (g.ν_iso (s.defect_iso t).some).trans pay
  have h := g.tendsto_cost_real _ (e ▸ ENNReal.ofReal_ne_top)
  change g.ν (g.F.obj _) = _ at e
  rwa [e, ENNReal.toReal_ofReal nz] at h

variable {v : Vigil x U y} {x₀ : Qty} {t : Batch v.machine.N} {fee : v.Fee} {h : ℝ}
  {r : Receipts v.machine t} {m : Stamping t}

lemma covers (auth : v.Authorized)
    (split : Split.Vouches v.s₀ v.a.lamps x₀ t) :
    v.Covers x₀ t := by
  intro m stamp r valid
  apply Split.transfer (s := v.s₀)
    (fun i _ k u => v.Seen i u.root ∧ v.Numbered i u.root.pay k)
  intro _ k u pick
  exact auth.seen _ k _ (split.selectors r m valid stamp pick).1

private lemma aligned (d : v.Copy) (auth : v.Authorized)
    (b : v.Bounded h fee) (ready : v.Ready h fee d)
    (split : Split.Vouches v.s₀ v.a.lamps x₀ t) (valid : Receipts.Valid U r) :
    ∀ᶠ i in U.f, ∀ j,
      (v.raw (v.lower d)).cut i (r i j).root =
        ((v.a.lamps i).τ.app _).push ((v.raw d).cut i (r i j).root) ∧
      (v.a.lamps i).ν
          (((v.raw d).cut i (r i j).root).defect
            ((v.raw (v.lower d)).cut i (r i j).root)) =
        v.wages d i (r i j).root := by
  obtain ⟨_,stamp⟩ := split.marking
  have seen := covers auth split _ stamp _ valid
  apply v.a.epoch.eventually_iff.mpr
  filter_upwards [auth.rolls b ready, v.a.epoch.eventually_iff.mp seen]
    with i rolls seen
  filter_upwards [rolls.2, seen] with j ok sj k
  have paid := ok.2.2 _ (sj k).1
  refine ⟨paid.width, ?_⟩
  have e := (div_eq_iff ((v.s₀.s j).unit_pos _).ne').mp (paid.amount _ (sj k).2)
  rw [(sj k).2] at e
  unfold wages
  rw [ok.1.same]
  exact e

variable {z : ℝ} {hi lo : v.Bill t}

private lemma bill (auth : v.Authorized)
    (split : Split.Vouches v.s₀ v.a.lamps x₀ t)
    (full : ∀ i, (v.a.lamps i).Full)
    (nz : 0 ≤ z) (worth : v.fog.ν (hi.defect lo) = ENNReal.ofReal z)
    {d} (b : v.Bounded h fee) (ready : v.Ready h fee d)
    (valid : Receipts.Valid U r)
    (high : (v.raw d).airClaim v.s₀ r = hi)
    (low : (v.raw (v.lower d)).airClaim v.s₀ r = lo) :
    v.Presented d t hi lo z r ∧ lo = (v.fog.depth _).push hi := by
  have fee := aligned d auth b ready split valid
  obtain ⟨f,hf⟩ := split.imports r valid
  have H := (hf.push _).trans high
  have L := (hf.push _).trans low
  constructor
  · rw [← H, ← L] at worth
    have w := limit v.fog _ _ hf.iso nz worth
    rw [haze.cost_eq] at w
    refine ⟨high, low, w.congr' ?_⟩
    filter_upwards [fee] with i good
    exact (Split.fee r (v.raw d) (v.raw (v.lower d)) i (full i)).trans <|
      Finset.sum_congr rfl fun j _ => congrArg (· * _) (good j).2
  · rw [← L, ← H, ← Mor.seq_push, Fog.natural, Mor.seq_push,
      Fog.depth_obj]
    apply congrArg
    rw [← Fuse.cut_push]
    exact
      v.fog.cut_congr (fee.mono fun i good =>
        Split.charge_width r _ _ i (full i) (fun j => (good j).1))

theorem record {kit}
    (auth : v.Authorized) (b : v.Bounded h fee)
    (an : Anchor v.s₀ v.a.lamps kit)
    (reckon : Reckons v.s₀ v.a.lamps)
    (sw : Swarm v.s₀ x₀ t)
    (exists_ : ∃ r : Receipts v.machine t, Receipts.Valid U r)
    (dues : ∀ r : Receipts v.machine t, Receipts.Valid U r →
      (v.annual.plate 0 fee).airClaim v.s₀ r = hi ∧
      (v.annual.plate 0 (Pillar.addC fee v.W)).airClaim v.s₀ r = lo)
    (nz : 0 ≤ z) (worth : v.fog.ν (hi.defect lo) = ENNReal.ofReal z) :
    v.Recorded x₀ t fee hi lo z := by
  have split := Split.vouches an sw exists_
  have pay {h d} (b : v.Bounded h fee) (ready : v.Ready h fee d) r (valid : Receipts.Valid U r) :
      v.Presented d t hi lo z r ∧ lo = (v.fog.depth _).push hi := by
    have le {P Q : PIT.Plate v.a.lamps} (f : OrdLE v.s₀ x₀ P Q) :
        P.airClaim v.s₀ r ≤ Q.airClaim v.s₀ r :=
      (subtle_iff_air ..).mp ((reckon sw valid).order f)
    obtain ⟨H,L⟩ := dues r valid
    obtain ⟨i,j⟩ := auth.hi b ready x₀
    obtain ⟨k,l⟩ := auth.lo b ready x₀
    exact bill auth split an.full nz worth b ready valid
      ((le j).antisymm (le i) |>.trans H) ((le l).antisymm (le k) |>.trans L)
  obtain ⟨_,valid⟩ := exists_
  obtain ⟨_,ready⟩ := auth.exists_ready b
  exact ⟨auth, ⟨_,b⟩, split, covers auth split, (pay b ready _ valid).2,
    fun b ready r valid => (pay b ready r valid).1⟩

end Vigil
end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
