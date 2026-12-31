module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Treaty
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Patch.Zoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.CropWage
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Plains
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Earned treaty after cropping

Renewal on both bare and paid routes follows from `Cuisine.CropWage`: placement
validity lifts from unary to joint, and adding any pitch to the
pose width is eligible for cropping collectors.
Charges and the carrier likewise use collector equality. For
the carrier, spatial domination over the original mask suffices
assuming monotonicity under crop, as in Zither.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lease
open Cuisine Primetime Stereo Tide PIT Supply Emission
open scoped Ac

variable [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  (C : Worth.Patch S)
  {K : Ac.{0}} [Tensor K]
  {I : Type} {T : Theme I} {U : UFrame I}
  [U.CI]
  {x : Years K T} {t : Twin}
  {m : T.Records}
  {z : Zoom t (Worth.Mask S)}
  {r : Recipe U (x.lamp m) (Worth.Mask S)}
  {k : Bool → XP.Narrow x}
  {c : ℝ}

omit [Serre.Available] in
private theorem sub (i : Bool) : subface t i ⊆ t.face := by
  cases i
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

theorem PairTreaty.crop {fee}
    (h : PairTreaty z r k c)
    (good : Recipe.Good (m.station U t.face) r z.σ.Wide fee)
    (mono : ∀ i q b b' Ω, z.cross i q b b' Ω → z.cross i q b b' (C.crop Ω)) :
    PairTreaty (C.focus z) (r.crop C) k c := by
  have : (m.station U t.face).U.CI := ‹U.CI›
  -- avoid dependent casts on subobjects by spelling out the
  -- collector dependence in each portion
  refine ⟨⟨fun i pin => ?_, fun i pin => ?_⟩, ?_, ?_, ?_⟩
  · exact (h.paid i pin).crop C good
      (fun _ _ pose => pose.wide)
      (fun _ _ p _ w => w.add (p.white.supports.mono (sub i)) p.white.nonneg)
      (fun _ _ _ _ ok => ok.2.1.enlarge ⟨rfl,rfl,sub i⟩)
  · exact (h.bare i pin).crop C good
      (fun _ _ pose => pose.wide)
      (fun _ _ p _ w => w.add (p.1.supports.mono (sub (!i))) p.1.nonneg)
      (fun _ _ _ _ ok => ok.2.1.enlarge ⟨rfl,rfl,sub (!i)⟩)
  · intro i q b a _ _ _ l sw Ω
    change rk (Wage.pot ((r.crop C).total Ω q a) ((salary z r k i).cut q b a)) = _
    rw [good.total_crop C l.wide sw]
    exact h.charges i l sw _
  · intro i q b b' Ω l r' c a _ _ _ sw
    change Wage.pot ((r.crop C).total Ω q a) ((salary z r k i).cut q b a) ≤
      Wage.pot ((r.crop C).total Ω q a) ((salary z r k (!i)).cut q b' a)
    rw [good.total_crop C l.wide sw]
    exact h.carrier _ _ _ _ _ l r' (mono _ _ _ _ _ c) sw
  · intro i q b b' Ω δ l r' allow a _ _ _ sw
    change rk (Wage.pot ((r.crop C).total Ω q a) ((salary z r k i).cut q b a) ⊔
      Wage.pot ((r.crop C).total Ω q a) ((salary z r k (!i)).cut q b' a)) ≤ _
    rw [good.total_crop C l.wide sw]
    exact h.capacity _ _ _ _ _ _ l r' allow sw

end OAI.NumberTheory.Langlands.LatticeModifications.Lease
