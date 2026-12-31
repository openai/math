module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Commission
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Stock
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.TrailOps
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Pivot
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Page.Crest
import OAI.NumberTheory.Langlands.ED.Fabric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Commission → mission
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

def brace (t : Tube L.Z d X) (Y : L.Spool) : Tube L.Z d (X.tensor Y) :=
  ⟨t.C,t.p,fun i => (X.wr Y).comp (t.act i),fun i W => (t.lat i W).tensor Y.h.form⟩

variable {p q : L.CompactPt → ℝ} {f : L.Z} {z zf : (L.groundKit H).T 2} {δ : ℝ}
variable {a : ED.Shape d} {P : Page X} {t : Tube L.Z d X}

structure Fit (m : Metering (L.groundKit H)) (p q : L.CompactPt → ℝ)
    (f : L.Z) (z zf : (L.groundKit H).T 2) (δ : ℝ) (a : ED.Shape d)
    (t : Tube L.Z d X) (P : Page X) : Prop where
  works : t.Works L.yBack L.hScalar
  lat x : P.lat x = t.lat x (shapeWidth a)
  aim : Aimed m t a z δ
  aimf : Aimed m (freeze t f) a zf δ
  course : X.Course (fun x => t.lat x 0) p q δ

lemma Aimed.brace (h : Aimed m t a z δ) (hy : Y.Pos) :
    Aimed m (brace t Y) a z δ :=
  fun _ φ g e => h _ φ (g.wr hy) e

variable (hv : L.hScalar.Valid) (τ : L.transverse.Tariff) [B.R.Spot] [L.WindowDepth]

include hv τ in
lemma Fit.brace (h : Fit m p q f z zf δ a t P) (hy : Y.Pos) :
    Fit m p q f z zf δ a (brace t Y) (P.pad (wrapSelf Y)) where
  works := ⟨h.works.pos.tensor hy,h.works.paints.wr valid_gridBack _,fun i =>
    Scalar.Fabric.spect (ρ := t.act i) (h.works.fabric i) hv hy⟩
  lat x := by
    change (((Bundle.tensor (P.slot x) Y.h).form).reframe ((P.frame x).tensor (.refl _))) =
      (t.lat x _).tensor Y.h.form
    erw [← h.lat x, Page.lat, Form.tensor_reframe_left, Bundle.tensor_form]
  aim := h.aim.brace hy
  aimf := h.aimf.brace hy
  course := h.course.wr τ (Spool.boundedLat_const (.refl τ))

variable [L.Stock]
variable [L.Coffers] {S : Set L.Z} {F U : Pattern L.Z}

omit [SecondCountableTopology T.K] [Division] [Algebra K0 B.k] [L.BenchKit] [L.Running]
  [Points B.k] [Points.FramesAPI B.k] [B.R.Spot] [L.WindowDepth] [L.Stock] [L.Coffers] in
lemma rank_one (X : L.Spool) (hy : Y.h.rank = 1) : (X.tensor Y).h.rank = X.h.rank := by
  have h : (X.tensor Y).h.rank = X.h.rank * Y.h.rank := L.H.rank_tensor ..
  rw [h,hy,mul_one]

include hv τ

lemma finish (h : Fit m p q f z zf δ a t P)
    {Ω c} (high : P.Peak F U Ω S c) (b : P.Budget S c δ)
    (low : ∀ r, r < X.h.rank → P.Pit U Ω r) :
    Mission m S F U p q f z zf δ := by
  obtain ⟨Z,hZ,i,hi⟩ := Stock.fit_wire P.base X.tag
    (b.rank.trans (L.H.rank_iso (L.H.gen.iso X.link)))
  let Y := Spool.hard L Z
  have hj : (wrapSelf Y).Strict := Bundle.strictIso_refl _
  have g := h.brace hv τ (show Y.Pos from lt_of_lt_of_eq zero_lt_one hZ.symm)
  refine ⟨_,_,_,_,_,g.works,g.aim,g.aimf,g.course,?_⟩
  rw [← funext g.lat]
  exact Page.cast_slip τ g.works.pos
    (hi.trans (Bundle.strictIso_mapIso _ _ (L.H.obj.iso (X.tensor Y).link)).symm)
    (high.pad hj hZ) (fun r hr => (low _ (hr.trans_eq (rank_one X hZ))).pad hj hZ)
    (b.pad _ hZ)

variable [HaveDiffuse] [Division.Laws] [PencilExtension.{0}]

public theorem casts : Casts m := by
  rintro S F U p q f z zf δ ⟨d,_,X,s,D,a,W,h⟩
  obtain ⟨Z,hZ,t,ht⟩ := Stock.diffuse_spect (L := L)
  let Y := Spool.hard L Z
  have hj : (wrapSelf Y).Strict := Bundle.strictIso_refl _
  have k : Fit m p q f z zf δ a s.air.tube (s.page W) :=
    ⟨h.good.air.works,fun x => by rw [h.shape]; rfl,h.aim,h.aimf,h.course⟩
  obtain ⟨Ω,⟨_,_,e,r,b⟩,lo⟩ := h.sandwich
  refine finish hv τ (k.brace hv τ (show Y.Pos from lt_of_lt_of_eq zero_lt_one hZ.symm))
    ((h.good.rises hv ht e).peak (r.pad hj hZ)) (b.pad _ hZ) ?_
  intro r hr
  obtain ⟨_,e,s⟩ := lo r (hr.trans_eq (rank_one X hZ))
  exact (h.good.rises hv ht e).pit (s.pad hj hZ)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
