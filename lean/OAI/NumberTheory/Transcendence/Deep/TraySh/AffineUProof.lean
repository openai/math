module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.AffineU
public import OAI.NumberTheory.Transcendence.Deep.TraySh.PinBC
import OAI.NumberTheory.Transcendence.Geo.Cx.HomScalar

/-!
# Proof of affine U comparison

We have a map of log families from characteristic zero to an integral
model. Take U of the model's global sections. When the map satisfies
`Fit`, this U computes the generic de Rham cohomology after rationalization.

Factor via the pin site to realize this as base change for complex-valued
cohomology. We already proved the needed statement `pin_hbc` by passing
to the cohomology of the associated graded; the pin map supplies both a
quasi-coherent model and the comparison on sections. After base change
we can evaluate to de Rham and use the Poincaré lemma.
-/

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.AffineU

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  TraySh.U TraySh.U.map

universe u v
variable {J : Type u} [Category.{v} J]

private abbrev σ := algebraMap ℤ ℚ

/-- There are scalar actions making this map a cohomological base change. -/
private def Cross {A B : Cx} (f : A ⟶ₖ B) : Prop :=
  ∃ (_ : A.Scalar ℤ) (_ : B.Scalar ℚ), f.HBC σ

private lemma stack {X A B Y : Cx} {a : X ⟶ₖ A} {f : A ⟶ₖ B} {b : B ⟶ₖ Y}
    (ha : a.Qiso) (hf : Cross f) (hb : b.Qiso)
    [sx : X.Scalar ℤ] [sy : Y.Scalar ℚ] :
    (b.comp (f.comp a)).HBC σ := by
  obtain ⟨s, t, h⟩ := hf
  have lin : a.Linear ℤ := by
    rw [show s = A.scalarInt by exact Subsingleton.elim ..,
        show sx = X.scalarInt by exact Subsingleton.elim ..]
    exact a.linear_int
  exact (hb.hbc_id b.linear_rat).comp (h.comp (ha.hbc_id lin))

attribute [local irreducible] Pin.fill CxSh.intoRsections
/-- Promotion from pin→sheaf base change via evaluation. -/
private lemma promote {S : Sites J} {A A' : Coeffs (Pin.sites J)} {B C : Coeffs S}
    (p : A.Arrow A') (f : A'.Arrow B) (g : B.Arrow C) (i : J)
    (ha : (A.obj i).BoundedBelow) (hf : Cross ((f.comp p).app i).rg)
    (hg : (g.app i).rg.Qiso)
    [sx : (A.pinned.obj (.op i)).Scalar ℤ] [sy : (C.Rsections.obj (.op i)).Scalar ℚ] :
    (((g.comp f).send.comp p.pinned).app (.op i)).HBC σ := by
  rw [← Coeffs.Arrow.send_pre, Coeffs.Arrow.comp_assoc, Coeffs.Arrow.send_post,
    (f.comp p).send_eq]
  exact stack (sx := sx) (sy := sy) (Pin.fill_into_qiso _ ha) hf hg

private lemma bound {S : Site} (A : TraySh S) :
    A.cdga.cx.BoundedBelow :=
  ⟨0, fun x => (A.stalk x).isGE_zero (A.stalk x).nonneg⟩

private lemma boundFil {S : Site} (A : TraySh S) (n : ℕ) :
    (A.fil n).cx.BoundedBelow := by
  obtain ⟨i, h⟩ := bound A
  refine ⟨i, fun x j hj => ?_⟩
  have := h x j hj
  change Subsingleton (((A.fil n).stalk x) j)
  infer_instance

private lemma hom_qiso {S : Sites J} {A B : Coeffs S} {f : A.Hom B}
    (h : f.Qiso) (i : J) : (f.arrow.app i).rg.Qiso := by
  change (f.app i).arrow.rg.Qiso
  rw [CxSh.Hom.rg_arrow]
  exact (h i).rg

private lemma hom_qiso_fil {S : Sites J} {A B : TrayCoeffs S} (f : A.Hom B) (h : f.FQ)
    (n : ℕ) (D : B.cdga.cx.Subcomplex) (e : B.fil n = D)
    (m : f.cdga.cx.MapsTo (A.fil n) D) (i : J) :
    ((f.cdga.cx.restrict m).app i).rg.Qiso := by
  subst D
  exact hom_qiso (h.fil_qiso n) i

open scoped nonZeroDivisors

private def Hit {S T : Site} {f : Geom T S} {A : TraySh S} {B : TraySh T}
    (u : TraySh.Map f A B) : Prop :=
  Cross u.cdga.cx.rg ∧ ∀ i, Cross (u.fil i).rg

private lemma Cross.mk {X Y : Cx} {f : X ⟶ₖ Y} [X.Scalar ℤ] [Y.Scalar ℚ]
    (h : f.HBC σ) : Cross f := ⟨_, _, h⟩

variable [Tray.U.GrLocality.{0, 0, 0, 0, 0}]
open PLRingSh.Chart
attribute [local instance] uScalar uStable

private lemma hit {S T : LogSch} (f : T ⟶ S) (fit : Fit f)
    (c : LogSch.Chart (Prelog.units ℤ).bundle S)
    (d : LogSch.Chart (Prelog.units ℚ).bundle T)
    (e : c.pin.post f.pl.pin = d.pin.pre (Prelog.unitsMap σ).bundle)
    (N : ℕ) :
    Hit ((d.pin.uMap d N (.id _) T.PL.fromPin rfl).comp
      (c.pin.uMap d.pin N σ f.pl.pin e)) := by
  have := fit.affine
  let p := T.PL.fromPin.comp f.pl.pin
  have eu : d.pin.post T.PL.fromPin = d.pre (Prelog.unitsMap (.id _)).bundle := rfl
  have ep : c.pin.post p = d.pre (Prelog.unitsMap σ).bundle :=
    Valid.map_comp_chart eu e
  have comp : (d.pin.uMap d N (.id _) T.PL.fromPin rfl).comp
      (c.pin.uMap d.pin N σ f.pl.pin e) = c.pin.uMap d N σ p ep :=
    Valid.comp_map _ _ _ le_rfl (PDBase.basic_map _) _ eu le_rfl (PDBase.basic_map _) _ e
  rw [comp]
  have lo : Pin.LocAt σ ℤ⁰ := by change IsLocalization ℤ⁰ ℚ; infer_instance
  have ho : Pin.LocAt (Pin.overSec (X := T.X) p.ring)
      ((ℤ⁰).map (c.pin.stalk Pin.pt).ring) := by
    have h : (c.pin.stalk Pin.pt).ring = algebraMap ℤ (S.PL.pin.A Pin.pt) :=
      Subsingleton.elim _ _
    rw [h]
    exact fit.loc
  have res := pin_hbc (X := T) σ c.pin d N p ep ℤ⁰ lo ho fit.strict
  exact ⟨Cross.mk res.1, fun n => Cross.mk (res.2 n)⟩

open Period LogFam

public theorem Theorem.assemblyStep [Tray.Poincare.{0}] : Theorem.{u, v} := by
  intro J _ X Y p g N ga i good fit
  have fq := g.basicFull_fq ga good (fun h => (ENat.natCast_ne_top _ h).elim)
  have z : Hit (((unpin Y N).app i).comp ((pullPin N σ p).app i)) :=
    hit _ fit ((chart X).app i) ((chart Y).app i)
      (congrArg PLRingSh.Chart.pin (PLRingCoeffs.Chart.congr_app (chart_fam σ p) i)) N
  constructor
  · intro sx sy
    exact promote (pullPin N σ p).cdga.cx (unpin Y N).cdga.cx (forms g ga) i
      (bound _) z.1 (hom_qiso fq.qiso i) (sx := sx) (sy := sy)
  · intro n sx sy
    exact promote ((pullPin N σ p).fil n) ((unpin Y N).fil n) (formsFil g ga n) i
      (boundFil _ _) (z.2 n)
      (hom_qiso_fil _ fq n _ (g.fil_eq_cut n) (forms_mapsTo g ga n) i)
      (sx := sx) (sy := sy)

end OAI.NumberTheory.Transcendence.Deep.AffineU
