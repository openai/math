module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacitySb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTail
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.BoothCapture
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.Stamp
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.FrameTest
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.ScreenHorizon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Obs.ObsBasic

/-!
# A perfect product sample hits the film
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

namespace Stamp

open Cohom

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {U : T.Screen y} {s : Seat U.F}
    {b : U.Booth s}
    {A : T.Atlas} [A.Valid]
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [ActiveTapeAPI] [OpticAPI]
    [A.Unit] [U.R.Coherent] [LengthComplete s.H]
    {X : B.R.N} {S : Sb (U.bundle X).obj}
    {w : ℝ} {hw : 0 < w} {p : (T.prod J).pred (A.wire hw.le ⊗ₒ X)}
    (h : b.Stamp A hw S p)
    {V : Sb (s.wire (A.wire hw.le ⊗ₒ X))}

include h

omit [SecondCountableTopology T.K] [OpticAPI] [A.Unit] [U.R.Coherent]
  [LengthComplete s.H] in
theorem lift : ∃ V, U.see (s.cut V) = p :=
  (horizon b.shows b.degree b.seat _).mpr ⟨h.stage,h.watches.const⟩

theorem hits (hv : U.see (s.cut V) = p) :
    (s.wire.mul _ _).inv.push V ≤
      (b.film A).still hw ((s.ciso X).inv.push S) := by
  let c := b.capture A
  apply (c.test hw _ _).mpr
  have hw' := h.watches.obs
  rw [← b.frame_base, ← b.frame_piece A hw V hv h.watches.const] at hw'
  have hp := hw'.pull (c.uncharged (s.wire X)) (b.frame.app X).hom
  let g := (IsoA.refl ((b.e.atlas A).label.source.T w).obj).tensor (b.frame.app X)
  erw [← g.hom_monic.pull_push (c.piece hw _),
    ← (b.frame.app X).hom_monic.pull_push (c.φ.sub ((s.ciso X).inv.push S))]
  exact hp

theorem length (hv : U.see (s.cut V) = p) :
    (len s.H).sb ((s.wire.mul _ _).inv.push V) =
      U.R.capacity w ((s.ciso X).inv.push S).obj := by
  refine le_antisymm (((len s.H).sb_mono (h.hits hv)).trans ((b.film A).bound hw _)) ?_
  rw [(len _).sb_push_monic (s.wire.mul _ _).inv_monic,
    U.R.capacity_push_of_monic w (s.ciso X).inv_monic]
  refine h.size.trans ?_
  rw [← hv]
  exact ((U.emb.rk_app _).trans (b.seat.rk_cut V)).le

end Stamp

open Cohom

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {U : T.Screen y} {s : Seat U.F}
    {b : U.Booth s}
    {A : T.Atlas} [A.Valid]
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [ActiveTapeAPI] [OpticAPI]
    [A.Unit] [U.R.Coherent] [LengthComplete s.H]
    {X : B.R.N} {S : Sb (U.bundle X).obj}

theorem hit_of_stamp (V : ∀ w : Wide, Sb (s.wire (A.wire w.2.le ⊗ₒ X)))
    (h : ∀ w, b.Stamp A w.2 S (U.see (s.cut (V w)))) :
    (b.film A).Hit ((s.ciso X).inv.push S)
      (fun w => (s.wire.mul _ _).inv.push (V w)) := by
  refine ⟨fun w => (h w).hits rfl, ?_⟩
  refine ((U.R.tendsto_capacity_sub_chi ((s.ciso X).inv.push S).obj).comp
    tendsto_wide).congr fun w => ?_
  exact congrArg (· - _) ((h w).length rfl).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth
