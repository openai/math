module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Tube
public import OAI.NumberTheory.Langlands.DiffusePencil
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Framed.TileShift
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Back.Paint
import OAI.NumberTheory.Langlands.ED.Fabric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Weaving and pivot parameter
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

open FundamentalCurve

public lemma fresh_pair {C D : Type} [CommRing C] [CommRing D]
    {f : C →+* D} {z : D} (h : Trop.FreshParam f z) {a b} (hc : IsCoprime a b) :
    IsUnit (f a + f b * z) := by
  let p (i : Fin 2) := if i = 0 then a else b
  have hd : Ideal.span (Set.range p) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have ha : a ∈ Ideal.span (Set.range p) := Ideal.subset_span ⟨0, rfl⟩
    have hb : b ∈ Ideal.span (Set.range p) := Ideal.subset_span ⟨1, rfl⟩
    obtain ⟨u,v,e⟩ := hc
    exact e ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hb)
  rw [mul_comm _ z]
  simpa [Fin.sum_univ_two, p] using h _ _ hd


open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}
open ED
variable [Division] [Algebra K0 B.k]
variable {b : Back L ι} {s : Scalar L.H}
variable {X Y Z : L.Spool} {d e : Type} [Fintype d] [Fintype e]
variable {t : Tube ι d X} {u : Tube ι e Y}

lemma Tube.Works.hasFabric (ht : t.Works b s) (i) : s.Fabric X.h t.p (t.act i) (t.lat i) :=
  ht.fabric i


variable (hb : b.Valid) (hs : s.Valid) (hl : s.TileLaw L.scalarHom)

include hb hl in
lemma Tube.Works.tile (ht : t.Works b s) (i) : t.p.Tile X.h (t.act i) (t.lat i) := by
  obtain ⟨A, g, ha, hg, hr, he⟩ := ht.fabric i
  rw [← he]
  refine hl ha hg hr (fun c => ?_)
  change X.h.form.pole X.h.form _ < ⊤
  rw [Arith.Form.pole_lt_top, Arith.Bundle.bip_form, Arith.Bundle.rational_form]
  exact (ht.paints.strict hb i c).rat

variable [HaveDiffuse]

include hb hs hl in
lemma Tube.Works.walks (ht : t.Works b s) (hZ : Z.Pos)
    {x : Mor Z.h.inB Z.h.inB} (hx : x.Diffuse) :
    ∃ v : Tube ι d (X.tensor Z), ∃ f, t.Pads v f ∧ v.Works b s ∧ v.Walks := by
  obtain ⟨C, τ, f, z, hτ, hz, hf, hz'⟩ := ht.paints.fresh hb (Z := Z) hx
  let v : Tube ι d (X.tensor Z) :=
    ⟨C, t.p.map f, τ, fun i W => (t.lat i W).tensor Z.h.form⟩
  have hv : v.Works b s :=
    ⟨ht.pos.tensor hZ, hτ, fun i => ((ht.hasFabric i).spect hs hZ).map f (hf i)⟩
  have hp : v.p.HasPivot z :=
    fun W y => fresh_pair hz (t.p.coprime W y)
  refine ⟨v, f, ⟨hZ, rfl, hf, fun _ _ => rfl⟩, hv,
    hp.route, fun i => (hv.tile hb hl i).follows hp (fun W => ?_)⟩
  have he : Z.h.form.Integral Z.h.form (L.H.gen.map x) := by
    rw [Arith.Bundle.integral_form]
    exact ⟨x, rfl⟩
  change Arith.Form.Integral _ _ (KEnd.hom (τ i z))
  rw [hz']
  exact (t.lat i W).integral_aid.tensor he

variable [Division.Laws] [PencilExtension.{0}] [Framed.ProductLaw]
include hb hs hl

public theorem weaving (hr : ∀ a, L.H.kEnd (L.scalarHom (algebraMap K0 B.k a)) = s a)
    (hZ : Z.Pos) {x : Mor Z.h.inB Z.h.inB} (hx : x.Diffuse) : Weaving b s where
  tile h := h.tile hb hl
  walks h := ⟨Z, h.walks hb hs hl hZ hx⟩
  weave {d e} _ _ {X Y t u} ht hu := by
    obtain ⟨C, τ, f, g, j, hj, hτ, hf, hg⟩ :=
      ht.paints.product_frame hu.paints hb (Z := Z) hx t.p u.p
    choose N hN eq using fun i => Scalar.Fabric.product hs hr hj (τ := τ i) (hf i) (hg i)
      (ht.hasFabric i) ((hu.hasFabric i).spect hs hZ)
    exact ⟨Z, ⟨C,j,τ,N⟩, f, g, ⟨hZ, hj, hf, hg, eq⟩,
      ht.pos.tensor (hu.pos.tensor hZ), hτ, hN⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
