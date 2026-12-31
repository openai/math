module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Shipment
import OAI.NumberTheory.Langlands.Obs
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Transfers along shipments

See also `../Spyglass/Good/SpyglassValid`; the program replay here is a
generalization of that argument.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Shipment

open scoped Ac

/-! Partial presentations: the output arrows of the transported
request agree up to the identifications of source (realization)
and target (view). This handles cokernel length and the mask test. -/

section

variable {A B : Ac} [Abel A] [Measured A] [Abel B] [Measured B]

lemma fitSquare {L : AF A B} (h : L.Scales 1)
    {X Y : A} {X' Y' : B} {f : Mor X Y} {f' : Mor X' Y'}
    (s : IsoA (L X) X') (t : IsoA (L Y) Y')
    (sq : L.map f ≫ₐ t.hom = s.hom ≫ₐ f')
    {U : Sb X} {U' : Sb X'} (eq : s.hom.push (L.sub U) = U') :
    len B f'.range.quot = len A f.range.quot ∧
    (len B).sbDist U' f'.ker = (len A).sbDist U f.ker := by
  constructor
  · have r : (len B).rk f' = (len A).rk f := by
      rw [← (len B).rk_epic_seq s.hom_epic, ← sq, (len B).rk_seq_monic _ t.hom_monic, h.rk_eq]
    apply add_left_cancel (a := (len B).rk f')
    erw [(len B).sb_add_quot, r, (len A).sb_add_quot, ← (len B).iso t, h.len_eq]
  · have k : s.hom.push (L.sub f.ker) = f'.ker := by
      rw [h.exact.sub_ker, ← t.hom_monic.ker_seq (L.map f), sq, Mor.ker_seq, s.hom_epic.push_pull]
    rw [← eq, ← k, ← h.sbDist_eq]
    unfold Length.sbDist
    rw [← Mor.push_sup, ← s.hom_monic.push_inf,
      (len B).sb_push_monic s.hom_monic, (len B).sb_push_monic s.hom_monic]

end

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {b b' : Base S} {s : Format}

/-- Put the stations on definitionally equal wires for the computations. -/
def align (x : Station b s) (t : {z : Station b' s // x.wire = z.wire}) : Station b' s :=
  { t.1 with
    wire := x.wire
    edge := by rw [t.2]; exact t.1.edge
    compare := by rw [t.2]; exact t.1.compare }

namespace Good

variable {x : Station b s} {t : {z : Station b' s // x.wire = z.wire}}
  {go : AF b.cat.ac b'.cat.ac}
  (g : Shipment x (align x t) go) (h : g.Good)

local notation "y" => (align x t)

/-- The shifted values agree whenever the inputs are related by the comparison. -/
def obsIso (h : g.Good) (i) (X : b.cat) (k) :
    IsoA (g.loc (obs (x.screen.view i) X k))
      (obs ((y).screen.view i) (go.untri.obj X) k) :=
  ((g.read i).app _).trans
    (((y).screen.view i).sampleIso (h.display.exact.shift X k).some)

include h in
lemma square (i : s.Label) (a : S) :
    g.loc.map (x.seed.run i a).hom ≫ₐ ((g.read i).app _).hom ≫ₐ
      ((y).screen.view i).map (g.u a).hom =
    (g.rel.app _).hom ≫ₐ ((y).seed.run i a).hom := by
  have e : (y).real.map ((IsoA.ofEq (congrFun g.eqw i)).hom ▷ₐ a) = aid _ := by
    change (y).real.map ((tRight a).map (aid _)) = _
    erw [AF.map_aid, AF.map_aid]; rfl
  erw [h.compare, e, Mor.aid_seq]; rfl

include h in
lemma output (i : s.Label) {a : S} {X : b.cat.ac} (f : Mor (b.w a) X) :
    g.loc.map (x.seed.output f i) ≫ₐ ((g.read i).app X).hom =
    (g.rel.app _).hom ≫ₐ (y).seed.output ((g.u a).inv ≫ₐ go.map f) i := by
  let V := (y).screen.view i
  have nat : g.loc.map ((x.screen.view i).map f) ≫ₐ ((g.read i).app X).hom =
      ((g.read i).app _).hom ≫ₐ V.map (go.map f) := (g.read i).natural f
  erw [Seed.output, Seed.output, AF.map_seq, Mor.seq_assoc, nat,
    ← Mor.seq_assoc _ ((y).seed.run i a).hom, ← square g h,
    Mor.seq_assoc, Mor.seq_assoc, ← AF.map_seq, ← Mor.seq_assoc (g.u a).hom,
    IsoA.hom_inv, Mor.aid_seq]
  rfl

include h in
lemma push {a : S} (M : x.layout.Mask a) (u : Request b a)
    (e : ℝ) (hu : x.Partial M u e) : ∃ u', (y).Partial M u' e := by
  have r (i : s.Label) :
      (g.rel.app _).hom.push (g.loc.sub (x.real.sub (M i))) = (y).real.sub (M i) := by
    erw [← h.scale.exact.rightExact.seq_sub, AI.push_sub]
  have E (i) := fitSquare h.scale _ _ (output g h i u.arrow) (r i)
  refine ⟨⟨go u.tgt, (g.u a).inv ≫ₐ go.map u.arrow⟩, ⟨?_, ?_⟩, ?_⟩
  · exact fun i => (E i).1.trans_le (hu.epi i)
  · exact fun i => (E i).2.trans_le (hu.mask i)
  · intro i
    let v (k) := obsIso g h i (b.cat.unpack u.tgt) k
    exact ⟨fun k l => (g.loc.map_isZero ((hu.pos i).1 k l)).of_iso (v k).symm,
      fun k l => (g.loc.map_isZero ((hu.pos i).2 k l)).of_iso (v k).symm⟩

/-! Pullback of the cable. At the left box:
* attach the identification of the two realizations to the bridge;
* identify viewed objects before applying the target station's `d`.
This is the only change of data, besides precomposition.

The send maps need not be equal: the seed objects themselves agree
only up to `g.u`. Compare sends via that isomorphism to get the
kernel identity. -/

def back (r : Run y) : Run x where
  p := r.p
  env := r.env
  cable := {
    loc := g.loc.seq r.cable.loc
    raw := r.cable.raw
    mu := go.seq r.cable.mu
    bridge := (((g.rel.post r.cable.loc).pre
      ((tLeft r.p.bat).seq (tLeft x.box))).trans r.cable.bridge)
    d := ((g.read s.box).post r.cable.loc).hom.seq (r.cable.d.pre go)
  }

lemma score (r : Run y) {v} (U : Sb (x.box ⊗ₒ v)) :
    (back g r).score U = r.score U := by
  have ic : (back g r).cable.internalCut U = r.cable.internalCut U := by
    let e := g.rel.post r.cable.loc
    change ((e.app _).hom ≫ₐ (r.cable.bridge.app _).hom).push
      (((x.real.seq g.loc).seq r.cable.loc).sub _) = _
    erw [Mor.seq_push, e.push_sub]
    rfl
  erw [Run.score, Cable.score, ic]
  rfl

lemma image_eq (r : Run y) (X) :
    ((back g r).cable.d.app X).range = (r.cable.d.app (go X)).range := by
  let e := r.cable.loc.iso ((g.read s.box).app X)
  change (e.hom ≫ₐ r.cable.d.app (go X)).range = _
  erw [Mor.range_seq, e.hom_epic.range, Mor.push_top]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
include h in
lemma send (r : Run y) (v) :
    (back g r).cable.send v ≫ₐ r.cable.mu.map (g.u _).hom = r.cable.send v := by
  let l := r.cable.loc
  let a := r.p.bat ⊗ₒ v
  let u := g.u a
  let V := (y).screen.view s.box
  let z := g.loc.map (x.seed.run s.box a).hom
  let R := (g.read s.box).app (b.w a)
  let H := g.rel.app (x.box ⊗ₒ a)
  let W := (y).seed.run s.box a
  have nat : l.map (V.map u.hom) ≫ₐ r.cable.d.app _ =
      r.cable.d.app _ ≫ₐ r.cable.mu.map u.hom :=
    r.cable.d.natural u.hom
  have key : H.inv ≫ₐ z ≫ₐ R.hom ≫ₐ V.map u.hom = W.hom := by
    erw [square g h, ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]
  change (((r.cable.bridge.app v).inv ≫ₐ l.map H.inv) ≫ₐ l.map z ≫ₐ l.map R.hom ≫ₐ
      r.cable.d.app _) ≫ₐ r.cable.mu.map u.hom =
    (r.cable.bridge.app v).inv ≫ₐ l.map W.hom ≫ₐ r.cable.d.app _
  erw [← key, AF.map_seq, AF.map_seq, AF.map_seq]
  simp only [Mor.seq_assoc]
  erw [nat]
  rfl

include h

lemma icc {X : b.cat} {a c} (e : x.price.Icc a c X) :
    (y).price.Icc a c (go.untri.obj X) :=
  ⟨fun _ z => h.display.high (e.1 z), h.display.low e.2⟩

lemma loss (X : b.cat) : (y).loss (go.untri.obj X) = x.loss X :=
  Finset.sum_congr rfl (fun _ _ =>
    ((len _).iso (obsIso g h s.box X _)).symm.trans (h.scale.len_eq _))

lemma sound {χ} {r : Run y} (hr : r.Sound χ) :
    (back g r).Sound (χ ∘ go.untri.obj) where
  charge := by intro _ _ _ e; exact hr.charge (e.map h.display.exact)
  charge_bound X := by rw [← h.display.mass]; exact hr.charge_bound _
  battery := hr.battery
  loc := h.scale.seq_one hr.loc
  raw := hr.raw
  cohom := by intro _ _ _ _ _ e; exact hr.cohom (h.display.exact e)
  bound X := by rw [← h.display.mass]; exact hr.bound (go.untri.obj X)
  value e := hr.value (icc g h e)
  defect e := by rw [image_eq, ← loss g h]; exact hr.defect (icc g h e)
  kernel v := by
    erw [← (r.cable.mu.iso (g.u (r.p.bat ⊗ₒ v))).hom_monic.ker_seq, send g h]
    exact hr.kernel v
  amplify U e := by rw [score, score]; exact hr.amplify U e

lemma waybillAligned : Waybill x y go.untri.obj where
  eqw := rfl
  partial' := push g h
  back q := ⟨⟨_, _, sound g h q.sound⟩, rfl, rfl, score g q.run⟩

end Good

public theorem Good.waybill {x : Station b s} {x' : Station b' s}
    {go : AF b.cat.ac b'.cat.ac} {g : Shipment x x' go} (h : g.Good) :
    Waybill x x' go.untri.obj := by
  obtain ⟨t, eq⟩ : ∃ t, x' = align x t := by
    refine ⟨⟨x', g.eqw⟩, ?_⟩
    cases x'; cases g.eqw; rfl
  subst x'
  exact Good.waybillAligned g h

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Shipment
