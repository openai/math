module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Early
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone.Extra
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Height
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canopy
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.TableAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.AirwavesService
public import OAI.ArithmeticGeometry.Langlands.RedBounds
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Gateway
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Ribbon
public import OAI.NumberTheory.Langlands.GaloisReciprocity.ForwardMeridian
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Supply
public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev

import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Booth
import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Broadcast
import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Capture
import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Seed

/-!
# The inverse step

This is the heart of the proof. Extract one stem from Bakery.
On its tower, supply the Workshop; *every* valid song then has
a geometric recording of all power traces. Thus detection applies
to the enlargements of the algebraic unitary irreducibles we want;
the tower-specific assertion transports to all towers by P6.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticGeometry.Langlands

open FundamentalCurve GlobalLanglandsGroup Canvas Inverse Angular Tiles Table Chamber _root_.NumberField

private theorem beat {K : Type} [Group K] [TopologicalSpace K]
    [GalCompact K] [Stabilizers K] [HasLoc K] [LocPlaced K] :
    Drums (clock K) := by
  intro p
  let v := FinPlace.ratEquiv.symm p
  obtain ⟨ht, x, hx, h⟩ := LocPlaced.aFrob_mem (K := K) (.id ℚ) v
  rw [v.q_rat, show v.p = p from FinPlace.ratEquiv.apply_symm_apply p] at ht
  refine ⟨x, hx, ?_⟩
  rw [← ht]
  exact h

variable [PeriodRings] [LocalWDData] [Spine] [Backbone] [BaseSpine]
  [Height] [HaveLeaf] [AirwavesService] [RedBounds] [Gateway] [TableAPI]

theorem inversion
    (hm : ∀ {B : Base} [B.Valid] (T : Tower B) [T.Valid], HasMeridian T.K)
    (hch : PNT.ChebotarevLaw .sharp) (hr : Ribbon.Theorem)
    (ht : Heights) (hb : Bakery) :
    InverseSpine := by
  obtain ⟨u, hu⟩ := hb
  have := hu.base
  have := hu.tower
  have := hm u.T
  have recd {S : Song u.T.K} (hS : S.Valid) : Recorded S.τ (clock u.T.K) := by
    obtain ⟨q, hq⟩ := heard S
    obtain ⟨Q, air, W⟩ := booth hch hr hu hS hq beat
    let d := ∑ i, (S.freq i).natAbs
    have hw (i) : |S.freq i| ≤ d := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast Finset.single_le_sum (f := fun i => (S.freq i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    obtain ⟨H⟩ := W.heights ht d hw
    intro p _ i
    exact (pack W H air hw).recorded i
  suffices Seed u.T.K by
    exact { toBaseSpine := inferInstance
            backwardZero := fun _ => this.backward _ }
  let P := Prolong.std u.T.K (.id ℚ) (Classical.arbitrary (InfinitePlace ℚ))
  obtain ⟨M, hM, o⟩ := HasMeridian.exists_meridian P
  exact seed P rfl _ ((galMask.index ..).trans M.index) M.c M.norm o.j o.mem o.arch
    (fun τ n m s => recd (S := ⟨M, τ, n, m⟩) ⟨hM, s⟩)

end OAI.NumberTheory.Langlands.GaloisReciprocity
