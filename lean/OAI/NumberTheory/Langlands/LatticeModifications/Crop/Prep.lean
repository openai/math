module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.PrepAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FiniteAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Pair
import OAI.NumberTheory.Langlands.LatticeModifications.Sizes
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Big

/-!
# Assay conclusion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open Filter EN Compression

variable {Leg : Type} [Fintype Leg] {clk : ClockData Leg}

private lemma highNumbers (h : Chassis clk) (x : Chip) :
    ∀ᶠ m in comap Micro.M atTop, ∀ l s, Numbers (h := h) ⟨x,m,l,s⟩ := by
  have u : ∀ᶠ m in comap Micro.M atTop, ∀ l, x.leafAmp m l ≤ 1 ∧
      ∑ r, h.wt x m l r ≤ m.lg^6 :=
    all_big fun b => b.lightweight x h
  filter_upwards [Rates.brashM,u] with m hm v
  intro l s
  exact ⟨⟨hm.1.1,hm.1.2.1,hm.2.2,hm.1.2.2⟩,(v l).1,(v l).2⟩

variable [ShellAPI] [ThermalNaturalAPI] [FiniteAPI] [ReadAPI] [ActAPI]

private lemma assemble [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {h : Chassis clk}
    (D : Vox R p C)
    {P : Pool} {j : LeafJob h} {l : Lane P j p} {i : Ink P D.geo}
    (k : Numbers j) (hq : D.choir.Valid) (air : D.OnAir h j.x j.m)
    (vl : l.Valid i D.choir) :
    Assay j.m i (l.light D.choir D.tuner) l.correction := by
  have clear x τ (hx : P.admits x τ) : Chassis.Songs.Clear (l.route τ) :=
    fun r => ⟨(vl.pose hx r).sane,(vl.pose hx r).bounded⟩
  refine vl.assay k (fun r => ?_)
    (fun x τ hx => air.taut (clear x τ hx)) (fun x τ hx y ρ hy => ?_)
  · have ripe := air.ripe j.l r
    have p := hq.player (j.rate r)
    exact {
      massive := k.massive
      shell := air.resonant.shell p ripe
      moves := p.moves ripe.valid
      error := fun hz hb => (air.inTune _ _ _ hz hb).error _
      ray := by
        intro z hz hb t s ht hs
        rw [RateAtlas.Family.dist_sq_apply, RayBeam.ray _ ht hs]
        have e : (msg j D.tuner r).disp (D.geo.pull (R (j.rate r))) (j.rate r) =
            (msg j D.tuner r).disp (D.geo.pull (R 1)) 1 := by
          unfold Msg.disp correction
          rw [(hq.sameConstants (j.rate r) 1).c2_eq]; rfl
        rw [e, ← (air.inTune _ _ _ hz hb).variance_eq]
        ring
    }
  · have eq := (air.caliber (clear x τ hx) (clear y ρ hy)).same
    unfold Vibe.pilotBeam
    rw [Vibe.pilot_eq eq]

theorem PrepAPI.proved : PrepAPI where
  prepare := assemble
  numbers := highNumbers

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
