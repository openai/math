module

public import OAI.NumberTheory.Langlands.Motif
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Sight
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mission

/-!
# Aiming in woven tubes
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
open Pairing ED Forms
variable [Division] [Algebra K0 B.k] [L.BenchKit] [L.Running]
open scoped BenchKit
variable {X Y : L.Spool} {d : Type} [Fintype d]
variable [Points B.k] [Points.FramesAPI B.k]
variable {H : Harmonic L.ground.K} {m : Metering (L.groundKit H)}
open scoped PTensor

variable {e ι : Type} [Fintype e] [Fintype ι]
variable {Z : L.Spool} {s : Tube L.Z d X} {r : Tube L.Z e Y}
variable {w : Tube L.Z (d ⊕ e) (X.tensor (Y.tensor Z))}
variable {D : (d → GaussRat) → H → ℝ} {E : (e → GaussRat) → H → ℝ}
variable {x : ι → d → GaussRat} {y : ι → e → GaussRat}
variable {u v : ι → H} {f : L.Z} {t : H ⊗π[ℝ] H} {δ : ℝ}
variable (c : Clean H u v (fun k => D (x k) (u k)) (fun k => E (y k) (v k)) f t δ)
include c

local notation "K" => (L.groundKit H)

lemma aimWeave (hx : X.Pos) (hy : Y.Pos) {a b} (hw : s.Weave r w a b)
    {ν i z} (h : Sees m s ν i z D) (k : Sees m r ν 1 1 E)
    (hz : z ∈ ({1,f} : Set _))
    {φ : w.C →ₐ[B.k] (K).A ((K).ord 2)} {g}
    (hg : (X.tensor (Y.tensor Z)).Placed g)
    (he : ∀ z c, (K).eval _ ![z,1] (φ c) = g (w.act (ν z) c)) :
    Aim (m.marking _) (w.p.map φ) (motif x y) (spray H i z t) δ := by
  obtain ⟨_,hp,eh⟩ := h _ (φ.comp a) (hg.wr (hy.tensor hw.pos))
    (fun z c => (he z _).trans (congrArg _ (hw.left _ c)))
  obtain ⟨_,hq,ek⟩ := k _ (φ.comp b) ((hg.wl hx).wr hw.pos)
    (fun z c => (he z _).trans (congrArg _ (hw.right _ c)))
  refine aim_motif hp hq ?_ hz c (fun j => eh _ _) (fun j => ?_)
  · exact Framed.Splits.map hw.splits φ
  · simpa only [H.pull_one, one_apply_eq_self,TimeGroup.scale_one,one_mul]
      using ek (y j) (v j)

public lemma sprayWeave (hx : X.Pos) (hy : Y.Pos) {a b} (hw : s.Weave r w a b)
    (h : LiveSight m s D) (k : StillSight m r E) :
    Aimed m w (motif x y) (spray H 0 1 t) δ ∧
    Aimed m (freeze w f) (motif x y) (spray H 1 f t) δ :=
  ⟨fun _ _ => aimWeave c hx hy hw h.now (k _) (by simp),
    fun _ _ => aimWeave c hx hy hw (h.then_ _) (k _) (by simp)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
