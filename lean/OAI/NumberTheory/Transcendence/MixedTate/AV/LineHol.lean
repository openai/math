module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Theta
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmAn
import OAI.NumberTheory.Transcendence.Geo.Point.LocalFamily

/-!
# Holomorphic frames

Calculus of holomorphic frames. The code-based definition can be
used via a local condition: a frame is holomorphic at a point
if and only if its ratio with a regular frame is holomorphic.
-/

public section

open CategoryTheory AlgebraicGeometry Filter Topology

namespace OAI.NumberTheory.Transcendence.AGp
open Analytic

variable {M : Type*} [TopologicalSpace M] [Plots M] {m : M}
    {a b : M → ℂˣ}

lemma hol_expU (z : ℂ) : HolAt expU z :=
  regAt_complexUnits_iff.mpr (by simp; rw [holAt_iff]; exact analyticAt_cexp)

lemma hol_unit_div (ha : HolAt a m) (hb : HolAt b m) :
    HolAt (fun t => a t / b t) m := by
  simp only [div_eq_mul_inv]
  exact ha.mul ((regAt_complexUnits_inv _).comp hb)

variable {k : Type} [Field k] {s : (Sp k).pt ℂ}

lemma hol_gmUnit (g : (GmGroup k).pt s) : HolAt gmUnit g :=
  (Gm.regAt_ptEquiv ((GmGroup k).rawEquiv _ g)).comp (regAt_rawEquiv g)

lemma hol_gmOf (s : (Sp k).pt ℂ) (u : ℂˣ) : HolAt (gmOf s) u :=
  (regAt_rawEquiv_symm (G := GmGroup k) _).comp (Gm.regAt_ptEquiv_symm s u)

lemma hol_gmOf_iff : HolAt (fun t => gmOf s (a t)) m ↔ HolAt a m :=
  ⟨fun h => by simpa using (hol_gmUnit _).fun_comp h, fun h => (hol_gmOf _ _).comp h⟩

namespace LineHol

variable {X Y : SFT (Sp k)} {L N : X.X.Line} {x x' : M → X.pt s}

lemma lift (h : LineHol X L x a m) :
    (lineCode X L).HolLift x (fun t => gmOf s (a t)) m := h

lemma hol (h : LineHol X L x a m) : HolAt x m := h.lift.hol

lemma comp {D : Type*} [TopologicalSpace D] [Plots D] {d : D} {f : D → M}
    (h : LineHol X L x a (f d)) (hf : HolAt f d) :
    LineHol X L (fun t => x (f t)) (fun t => a (f t)) d :=
  h.lift.comp hf

lemma congr (h : LineHol X L x a m) (e : x =ᶠ[𝓝 m] x') (e' : a =ᶠ[𝓝 m] b) :
    LineHol X L x' b m :=
  h.lift.congr e (e'.fun_comp _)

lemma pull (f : Y ⟶ X) {y : M → Y.pt s}
    (h : LineHol X L (fun t => f.pt (y t)) a m) (hy : HolAt y m) :
    LineHol Y (f.hom.lineMap L) y a m := by
  rw [LineHol,lineCode_pull]
  exact h.lift.pull f hy

lemma of_pull {f : Y ⟶ X} {y : M → Y.pt s}
    (h : LineHol Y (f.hom.lineMap L) y a m) :
    LineHol X L (fun t => f.pt (y t)) a m := by
  rw [LineHol,lineCode_pull] at h
  exact h.of_pull

lemma const (x : X.pt s) (u : ℂˣ) :
    LineHol X L (fun _ => x) (fun _ => u) m :=
  (lineCode_zlt X L).holLift_const _ _

lemma mul (h : LineHol X L x a m) (h' : LineHol X N x b m) :
    LineHol X (L*N) x (fun t => a t * b t) m := by
  simpa [LineHol] using h.lift.add h'.lift

lemma div (h : LineHol X L x a m) (h' : LineHol X N x b m) :
    LineHol X (L/N) x (fun t => a t / b t) m := by
  simpa [LineHol] using h.lift.sub h'.lift

lemma inv (h : LineHol X L x a m) :
    LineHol X L⁻¹ x (fun t => (a t)⁻¹) m := by
  simpa [LineHol] using h.lift.neg

lemma pow (h : LineHol X L x a m) (n : ℕ) :
    LineHol X (L^n) x (fun t => a t ^ n) m := by
  simpa [LineHol] using h.lift.nsmul n

lemma one (hx : HolAt x m) (ha : HolAt a m) : LineHol X 1 x a m := by
  rw [LineHol,lineCode_one]
  exact Code.HolLift.zero_code hx (hol_gmOf_iff.mpr ha)

lemma of_one (h : LineHol X 1 x a m) : HolAt a m := by
  rw [LineHol,lineCode_one] at h
  exact hol_gmOf_iff.mp h.hol_of_zero

lemma mul_fun (h : LineHol X L x a m) (hb : HolAt b m) :
    LineHol X L x (fun t => a t * b t) m := by
  simpa using h.mul (one h.hol hb)

lemma div_fun (h : LineHol X L x a m) (hb : HolAt b m) :
    LineHol X L x (fun t => a t / b t) m := by
  simpa using h.div (one h.hol hb)

lemma ratio (h : LineHol X L x a m) (h' : LineHol X L x b m) :
    HolAt (fun t => a t / b t) m :=
  of_one (by simpa using h.div h')

lemma iff_ratio (h : LineHol X L x a m) :
    LineHol X L x b m ↔ HolAt (fun t => b t / a t) m :=
  ⟨fun h' => h'.ratio h, fun h' => by simpa using h.mul_fun h'⟩

lemma frame {u : X.X.Rawˣ} (hx : HolAt x m) (hu : L.RegAt (x m).val.support u.val) :
    LineHol X L x (fun t => (x t).val.evalU u) m := by
  obtain ⟨U,hm,hU⟩ := hu.exists_regOn
  obtain ⟨y,hy,e⟩ := (X.openImm U).exists_regAt_lift hx ((SFT.mem_range_openImm ..).mpr hm)
  have sec := unitCochain_section_pull (u := u) (L := L) (X.openImm U)
    (by rw [SFT.openImm_hom,Scheme.Opens.range_ι]; exact hU)
  refine (Code.HolLift.of_section sec hy).of_pull.congr e ?_
  filter_upwards [e] with t ht
  rw [Cochain.pull_val,ht,unitCochain_val]

lemma frame_iff {u : X.X.Rawˣ} (hx : HolAt x m) (hu : L.RegAt (x m).val.support u.val) :
    LineHol X L x a m ↔ HolAt (fun t => a t / (x t).val.evalU u) m :=
  (frame hx hu).iff_ratio

lemma ratio_reg (h : LineHol X L x a m) {f : X.X.Raw}
    (hf : L.RegAt (x m).val.support f) :
    HolAt (fun t => (x t).val.eval f / (a t).val) m := by
  obtain ⟨u,hu⟩ := L.exists_frame' (x m).val.support
  have h1 := regAt_complexUnits_iff.mp ((frame h.hol hu).ratio h)
  have h2 := (Scheme.pt.regAt_eval (hu.frame_iff'.mp hf)).fun_comp
    (f := fun t => (x t).val) (regAt_subtype.mp h.hol)
  apply (h2.mul h1).congr
  refine .of_forall fun t => ?_
  beta_reduce
  rw [Units.val_div_eq_div_val,Scheme.pt.val_evalU, ← mul_div_assoc,
    ← map_mul, mul_comm _ u.val,Units.mul_inv_cancel_left]

lemma map_iff {k' : Type} [Field k'] {Z : SFT (Sp k')} {q : (Sp k').pt ℂ}
    {z : M → Z.pt q} (f : Z.X ⟶ X.X)
    (hx : HolAt x m) (hz : HolAt z m)
    (e : ∀ t, f.pt (z t).val = (x t).val) :
    LineHol Z (f.lineMap L) z a m ↔ LineHol X L x a m := by
  obtain ⟨u,hu⟩ := L.exists_frame' (x m).val.support
  rw [frame_iff hx hu]
  rw [← e,Scheme.pt.support_pt] at hu
  rw [frame_iff (u := f.rawUnitMap u) hz (hu.pull ..)]
  simp only [← Scheme.pt.evalU_pt,e]

end LineHol
end OAI.NumberTheory.Transcendence.AGp
