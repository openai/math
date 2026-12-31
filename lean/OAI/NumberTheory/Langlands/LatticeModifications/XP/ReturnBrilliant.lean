module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Brilliance
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Returns
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ReturnPitch

/-!
# Returning brilliance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open scoped Ac
open Filter
open Supply
open scoped Topology
open PIT Emission

/-- Peeling supplies stretch for unary activated torches. -/
theorem relight {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I} {S : Theme I}
    {x : Years K S} {F : Face} {a : ℚ} {m : S.Records} {t : Narrow x} {d : ℕ}
    (peel : Peeling)
    (old : Aboard (m.station U F) (x.lamp m)) (lamp : ∀ i, (x i).lamp.Balanced)
    (pos : 0 < a) (unary : ∃ r, F.slots = {r})
    (h : Pledge (m.station U F) 3 (t.punch m) d a (t.duo F a m)) :
    t.LitUp U F a m d := by
  refine ⟨pos, unary, h, ?_⟩
  intro z c w z' j e
  change Live F a z c at w
  refine ⟨⟨j, w.nonneg, w.le.trans ?_⟩, fun k =>
    (peel old lamp rfl rfl rfl pos unary h w j e k).squeeze⟩
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => e _) pos.le

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T} {b : U.Branch V}
  {c : Calendar x b y} {F : Face} {m : S.Records} {n : T.Records} {p : ℝ}
  {a : ℚ} {t : Narrow x} {u : Narrow y} {d : ℕ}
  {w : Qty} {z z' : ℚ} {t' t'' : Narrow x} {u' u'' : Narrow y}

theorem Twinkles.brow_shore (r : Twinkles c F t u m n) (z) :
    Shore c F m n (brow t m z) (brow u n z) :=
  r.shore 0 z false

namespace Accord

variable (h : Accord c F m n p)
include h

theorem brilliant (peel : Peeling) {fare}
    (s : Surface t U F a m) (r : Twinkles c F t u m n) (c' : Plashes c F t u m n)
    (v : Brilliance u V F a n d fare) :
    Brilliance t U F a m d (fun w z => fare w z / p) where
  lit := relight peel h.old h.oldLamp v.lit.pos v.lit.unary (h.dial.pledge s.dial r c' v.lit.pledge)
  fee live := h.dial.limit .top (r.brow_shore _) (fun _ _ => v.fee live) _ _

theorem quoin (r : Twinkles c F t u m n) (s : Twinkles c F t' u' m n)
    (v : Quoin u u' V F n w z z') : Quoin t t' U F m w z z' :=
  h.dial.le (r.brow_shore z) (s.brow_shore z') v

theorem cloven (r : Twinkles c F t u m n) (s : Twinkles c F t' u' m n)
    (l : Twinkles c F t'' u'' m n)
    (v : Cloven u u' u'' V F n w z) : Cloven t t' t'' U F m w z where
  sup := h.dial.le .top ((r.brow_shore z).sup (s.brow_shore z)) v.sup
  inf_le := h.dial.le ((r.brow_shore z).inf (s.brow_shore z)) (l.brow_shore z) v.inf_le
  le_inf := h.dial.le (l.brow_shore z) ((r.brow_shore z).inf (s.brow_shore z)) v.le_inf

end Accord
end OAI.NumberTheory.Langlands.LatticeModifications.XP
