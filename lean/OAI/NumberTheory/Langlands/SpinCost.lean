module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Shore
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelFee
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MapPole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic

/-!
# Course transported from a radix move
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedAddMap

open scoped Ac
variable {C : Ac} {R : Arith} {F : AF C R.B} {ℓ : R.TorsionLength}
variable (m : BasedAddMap F F) {X : C}

def wave (L : Form (F.bundle X).gen) :=
  (m.form L).reframe (m.giso X)

lemma wave_origin : m.wave (F.bundle X).form = (F.bundle X).form := by
  rw [wave,AddMap.form_bundle, Form.reframe_eq_iff, Bundle.integral_form, Bundle.integral_form]
  exact ⟨⟨(m.ciso X).hom,rfl⟩, ⟨(m.ciso X).inv,rfl⟩⟩

lemma wave_move {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ (X : R.C) [IsTorsion X], ℓ (m.c X) = c * ℓ X)
    {L M : Form (F.bundle X).gen} {i j b}
    (h : ℓ.Within L M i b)
    (e : j.hom = m.arrow i.hom) (e' : j.inv = m.arrow i.inv) :
    ℓ.Within (m.wave L) (m.wave M) j (b * (c+1)) := by
  have k {L M : Form (F.bundle X).gen} {f} (hf : L.pole M f < ⊤) :
      ℓ.pole (m.wave L) (m.wave M) (m.arrow f) =
      ENNReal.ofReal c * ℓ.pole L M f := by
    rw [wave,wave,arrow,ℓ.pole_reframe, m.pole_form hc he hf]
  constructor
  · rw [← ℓ.pole_lt_top,e,k h.finite]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ℓ.pole_lt_top.mpr h.finite)
  · rw [e,e',k h.finite,k (f := i.inv) h.symm.finite, ← mul_add,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc,mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left h.cost hc).trans ?_
    rw [mul_add,mul_one,mul_comm b c]
    exact le_add_of_nonneg_right h.nonneg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedAddMap

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
open Pairing ED Forms
variable [Division] [Algebra K0 B.k] [L.BenchKit] [L.Running]
open scoped BenchKit
variable {X Y : L.Spool} {d : Type} [Fintype d]
open Spool
variable [T.FeeLift]
variable {U : B.R.NG} {A : Diagram d L.H.B}

omit [Division] [Algebra K0 B.k] [L.Running] in
lemma wave_wind (z : L.Z)
    {F G : Form (hard L U).gen} {i b} (h : L.transverse.Within F G i b) :
    L.transverse.Within ((L.rise z).wave F) ((L.rise z).wave G)
      ((hard L U).windIso z i) (b * (z.scale+1)) :=
  (L.rise z).wave_move z.scale_pos.le (FeeLift.tr L z) h
    (hard_wind U U z _) (hard_wind U U z _)

variable [B.R.Spot] [L.WindowDepth]

public lemma Plaque.live_course (t : L.transverse.Tariff) (P : L.Plaque A)
    {p e b} (h : L.Move P.spool.h (A 0) p e b) :
    P.spool.Course (fun z => P.live.tube.lat z 0) (p-e) (-p-e) b := by
  have we (z : L.Z) : (L.rise z).wave P.spool.h.form = P.spool.h.form :=
    (L.rise z).wave_origin
  have eq (z) : P.live.tube.lat z 0 =
      (L.rise z).wave ((Bundle.form (A 0)).reframe (P.g.e 0)) :=
    P.g.lat_push (L.rise z) 0
  constructor
  · obtain ⟨c,k⟩ := close_of_strict t (P.strict 0)
    refine ⟨c,fun z => ?_⟩
    have i := wave_wind (U := P.tag) z k
    have ef : P.spool.windIso z (.refl _) = .refl _ := IsoA.ext (P.spool.wind_aid z)
    erw [ef,← eq,we] at i
    exact i
  · obtain ⟨i,hp,hq,k⟩ := h.relocate t P.spool.h.strictIso_refl (P.strict 0)
    rw [Form.reframe_refl] at k
    refine ⟨i,P.spool.h.form,hp,hq,fun z => ?_⟩
    have j := wave_wind (U := P.tag) z k
    erw [we,← eq] at j
    exact j

omit [SecondCountableTopology T.K] [L.BenchKit] [L.Running]
  [T.FeeLift] [B.R.Spot] [L.WindowDepth] in
public lemma Plaque.still_bounded (t : L.transverse.Tariff) (P : L.Plaque A) (W) :
    P.spool.BoundedLat (fun z => P.still.tube.lat z W) :=
  let ⟨_,k⟩ := close_of_strict t (P.strict W)
  boundedLat_const (X := P.spool) (F := P.g.lat W) k

public lemma mounted_course (t : L.transverse.Tariff)
    (X Z : L.Spool) (hz : Z.h.rank = 1)
    (P : L.Plaque (A.post (tRight Z.h.inB))) (e : P.tag = (X.tensor Z).tag)
    {p q b} (h : L.Move X.h (A 0) p q b) :
    P.spool.Course (fun z => P.live.tube.lat z 0) (p-q) (-p-q) b := by
  apply P.live_course t
  change L.Move (L.wire P.tag) _ p q b
  rw [e]
  exact (h.wr (lt_of_lt_of_eq zero_lt_one hz.symm)).pre (L.H.obj.iso (X.tensor Z).link).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
