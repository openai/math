module

public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Candel
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.DialReturns
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Free

/-!
# Old surface for lit treasury returns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Costume

open scoped Ac
open Filter
open Supply
open scoped Topology
open PIT Emission

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}

namespace Treasury

theorem cut_free {S : Script} {x : Costume E S} (r : x.Treasury) (v : x.View)
    (f : (x.lamp v).Full) (m c k A) : (x.lamp v).Free ((r.torch v).cut m c k A) := by
  cases k
  · change (x.lamp v).Free (if c = 0 then ⊤ else r.coupon v m c A)
    split
    · exact Lamp.Free.top f.rich f.runs.some
    · rw [coupon, ← Mor.push_top]
      exact Lamp.Free.push f.rich f.runs.some (Lamp.Free.top f.rich f.runs.some) (r.award m c A)
  · exact Lamp.Free.bot f.rich f.runs.some
end Treasury

namespace Yearly.Treasuries

variable {I : Type} {U : UFrame I} {T : Theme I} {x : Yearly E T}

theorem dialSurface (r : x.Treasuries) (v : ∀ i, (x i).View) (e : E.On)
    (f : ∀ i, ((x i).lamp (v i)).Full)
    (staff : ∀ᶠ i in U.f, (x i).Staffed) (F a m κ) :
    XP.DialSurface κ (r.narrow v) U F a m where
  flat := by
    have h := r.flat v U F a m
    exact ⟨h.zone, h.low, h.zero⟩
  free {z c} _ k A _ _ := .of_forall fun i => (r i).cut_free (v i) (f i) (m i) c k (A i)
  mints := by
    filter_upwards [staff] with i hi c A _ _ w
    obtain ⟨_, h⟩ := (r i).plentiful e (m i) c A w
    exact ⟨_, h, Treasury.rank hi h⟩

theorem surface (r : x.Treasuries) (v : ∀ i, (x i).View) (e : E.On)
    (f : ∀ i, ((x i).lamp (v i)).Full)
    (staff : ∀ᶠ i in U.f, (x i).Staffed) (F a m) :
    XP.Surface (r.narrow v) U F a m := by
  have s := r.dialSurface v e f staff F a m 3
  exact ⟨s.flat, s.free, s.mints⟩

end Yearly.Treasuries
end OAI.NumberTheory.Langlands.LatticeModifications.Costume
