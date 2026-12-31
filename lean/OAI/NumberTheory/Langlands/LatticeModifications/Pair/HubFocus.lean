module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Detail
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PlotAPI
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cross

/-!
# Focused masks

A mask at an atom can be expressed as a subobject of an observation.
This file collects rules for such translations.
-/

@[expose] public noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

section transport

variable {C D E : Ac} [Abel D] [Abel E] {F : AF C D} {G : AF C E} {H : AF D E}
    (e : AI (F.seq H) G) {X Y : C}

/-- Transport a subobject via an extension and an isomorphism. -/
def usher (U : Sb (F X)) : Sb (G X) :=
  (e.app X).hom.push (H.sub U)

variable (h : H.Exact)

include h

theorem usher_sup (U V : Sb (F X)) : usher e (U ⊔ V) = usher e U ⊔ usher e V := by
  rw [usher, h.sub_sup, Mor.push_sup]; rfl

theorem usher_meet {I : Type} [Finite I] (U : I → Sb (F X)) :
    usher e (meet U) = meet (fun i => usher e (U i)) := by
  simp only [usher, sub_meet h, (e.app X).push_eq_pull, pull_meet]

theorem usher_pull (f : Mor X Y) (U : Sb (F Y)) :
    usher e ((F.map f).pull U) = (G.map f).pull (usher e U) := by
  apply (e.app X).hom_epic.pull_injective
  rw [usher, (e.app X).hom_monic.pull_push, h.sub_pull, ← Mor.seq_pull, ← e.natural,
    Mor.seq_pull, usher, (e.app Y).hom_monic.pull_push]
  rfl

theorem usher_range (f : Mor X Y) : usher e (F.map f).range = (G.map f).range := by
  rw [usher, h.sub_range]
  change (e.app Y).hom.push ((F.seq H).map f).range = _
  rw [← Mor.range_seq, e.natural, Mor.range_seq, (e.app X).hom_epic.range, Mor.push_top]

end transport

section focus

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] {h : House S}

namespace Atom

variable (i : Atom h) {a : S}

abbrev focus (U : Sb (i.wire ⊗ₒ a)) : Sb (i.view (h.w a)) := usher i.compare U

theorem focus_amp {B : S} (hi : i.Good) (hb : len S B = 1) (U : Sb (i.wire ⊗ₒ a)) :
    i.focus (amp B U) = (i.view.map (h.insert _ _ hb).hom).pull (i.focus U) := by
  have eq : (i.move B a hb).hom ≫ₐ (i.run a).hom =
      (i.run _).hom ≫ₐ i.view.map (h.insert _ _ hb).hom := by
    change (_ ≫ₐ _ ≫ₐ (i.run a).inv) ≫ₐ _ = _
    rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
    rfl
  change (i.run _).hom.push _ = (i.view.iso (h.insert _ _ hb)).hom.pull ((i.run a).hom.push _)
  rw [← hi.insert B a hb U, ← Mor.seq_push, eq, Mor.seq_push]
  exact ((i.view.iso (h.insert _ _ hb)).hom_monic.pull_push _).symm

theorem focus_pull {b : S} (ex : h.real.Exact) (f : Mor a b) (U : Sb (i.wire ⊗ₒ b)) :
    i.focus ((i.wire ◁ₐ f).pull U) = (i.view.map (h.w.map f)).pull (i.focus U) :=
  usher_pull i.compare ex f U

theorem focus_second [TensorMeasured S] (ex : h.real.Exact) {Y : S} (p : Program Y)
    (U : Sb (i.wire ⊗ₒ Y ⊗ₒ a)) :
    i.focus (p.second U) =
      (i.view.map (h.w.map (tAssoc _ _ _).hom)).pull (i.focus (amp p.bat U)) ⊔
      (i.view.map (h.w.map (p.cut.incl ▷ₐ a))).range := by
  have eq : (tLeft i.wire).sub ((tRight a).sub p.cut) =
      ((tLeft i.wire).map (p.cut.incl ▷ₐ a)).range := (tLeft_exact _).sub_range _
  rw [Program.second, eq, focus, usher_sup _ ex, usher_range _ ex]
  congr 1
  exact focus_pull i ex _ _

end Atom

section demand

variable {Y a : S} (u : Request h.toBase (Y ⊗ₒ a)) (p : Program Y) (hb : len S p.bat = 1)

/-- Intrinsic formula, natural even for transformations with no passive
counterpart! -/
def occupied (F : AF h.cat.ac h.coeff) : Sb (F (h.w (p.wire ⊗ₒ a))) :=
  (F.map (u.widen p hb).arrow).ker ⊔ (F.map (h.w.map (p.cut.incl ▷ₐ a))).range

theorem occupied_natural : Detail.Natural (occupied (h := h) u p hb) :=
  (Detail.natural_ker _).sup (Detail.natural_range _)

theorem occupied_eq [TensorMeasured S] (ex : h.real.Exact) {i : Atom h} (hi : i.Good)
    {U : Sb (i.wire ⊗ₒ Y ⊗ₒ a)}
    (hu : (i.output u.arrow).ker = h.real.sub U) :
    occupied (h := h) u p hb i.view = i.focus (p.second U) := by
  have e : i.focus U = (i.view.map u.arrow).ker := by
    change (i.run _).hom.push _ = _
    rw [← hu, Atom.output, Mor.ker_seq, (i.run _).hom_epic.push_pull]
  rw [i.focus_second ex, i.focus_amp hi hb, e]
  unfold occupied Request.widen
  simp only [AF.map_seq, Mor.ker_seq]

end demand

end focus

end OAI.NumberTheory.Langlands.LatticeModifications.Pair

/-!
## From atoms to a common landing

Showing that occupied masks match after rendering on an overlap. Also
transporting the playback estimates.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall S} {y : Hall S} {M : Type} [GeneralizedBooleanAlgebra M]

namespace Port

variable {h : Landing S} (p : Port x h) (i : h.shape.Label) {a : S}

/-- Send an arrow. -/
def sendArrow {T : x.cat.ac} (f : Mor (x.w a) T) : Mor (h.w a) (p.send T) :=
  (p.seed.app a).inv ≫ₐ p.send.map f

private def pane : AI ((x.w.seq (x.view (p.idx i))).seq (p.ext i))
    (h.w.seq (h.screen.view i)) :=
  ((p.compare i).pre x.w).trans (p.seed.post (h.screen.view i))

variable {p} (hp : p.Good)
include hp

private theorem render_def (U : Sb (x.wire (p.idx i) ⊗ₒ a)) :
    p.render i U = usher (p.pane i) ((x.atom (p.idx i)).focus U) := by
  rw [usher, Atom.focus, usher, (hp.scale i).exact.sub_push, ← Mor.seq_push]
  rfl

theorem obs_len (T : x.cat.ac) (j : ℤ) :
    len h.coeff (obs (h.screen.view i) (h.cat.unpack (p.send T)) j) =
      len x.coeff (obs (x.view (p.idx i)) (x.cat.unpack T) j) := by
  rw [← (hp.scale i).len_eq]
  let T' := x.cat.pack (x.cat.shift (x.cat.unpack T) j)
  obtain ⟨e⟩ := hp.shift (x.cat.unpack T) j
  exact (len h.coeff).iso (((p.compare i).app T').trans ((h.screen.view i).iso e)).symm

theorem detail {T : x.cat.ac} {f : Mor (x.w a) T} {U : Sb (x.wire (p.idx i) ⊗ₒ a)} {r w}
    (hD : Detail (x.view (p.idx i)) f ((x.atom (p.idx i)).focus U) r w) :
    Detail (h.screen.view i) (p.sendArrow f) (p.render i U) r w := by
  rw [render_def i hp]
  let g := (x.view (p.idx i)).map f
  let g' := (p.ext i).map g
  let V := (x.atom (p.idx i)).focus U
  have eq : ((p.pane i).app a).hom ≫ₐ (h.screen.view i).map (p.sendArrow f) =
      g' ≫ₐ ((p.compare i).app T).hom := by
    change (_ ≫ₐ (h.screen.view i).map (p.seed.app a).hom) ≫ₐ _ = _
    rw [Mor.seq_assoc, ← AF.map_seq, sendArrow, IsoA.hom_inv_seq]
    exact ((p.compare i).natural f).symm
  have mk : (len h.coeff).sbDist ((p.ext i).sub V) g'.ker ≤ r := by
    unfold g'
    rw [← (hp.scale i).exact.sub_ker, (hp.scale i).sbDist_eq]
    exact hD.mask
  have ep : len h.coeff g'.range.quot ≤ r := by
    unfold g'
    rw [← (hp.scale i).exact.sub_range, ← Detail.dist_top, ← AF.sub_top (p.ext i),
      (hp.scale i).sbDist_eq, Detail.dist_top]
    exact hD.epi
  obtain ⟨mk', ep'⟩ := Detail.conjugate _ _ eq mk ep
  refine ⟨mk', ep', fun j hj => ?_, fun j hj => len_faithful _ _ ?_⟩
  · rw [obs_len i hp]; exact hD.pos j hj
  · rw [obs_len i hp]; exact (len _).isZero (hD.support j hj)

variable (hx : x.Good)

include hx

private theorem render_meet {I : Type} [Finite I] (U : I → Sb (x.wire (p.idx i) ⊗ₒ a)) :
    p.render i (meet U) = meet (fun k => p.render i (U k)) := by
  simp only [render_def i hp, Atom.focus, usher_meet _ hx.scale.exact,
    usher_meet _ (hp.scale i).exact]

private theorem render_pull {a' : S} (f : Mor a a') (U : Sb (x.wire (p.idx i) ⊗ₒ a')) :
    p.render i ((x.wire (p.idx i) ◁ₐ f).pull U) =
      ((h.w.seq (h.screen.view i)).map f).pull (p.render i U) := by
  rw [render_def i hp, render_def i hp, Atom.focus_pull _ hx.scale.exact]
  exact usher_pull _ (hp.scale i).exact f _

variable [TensorMeasured S]

private theorem render_second {Y : S} (q : Program Y) (U : Sb (x.wire (p.idx i) ⊗ₒ Y ⊗ₒ a)) :
    p.render i (q.second U) =
    ((h.w.seq (h.screen.view i)).map (tAssoc _ _ _).hom).pull (p.render i (amp q.bat U)) ⊔
      ((h.w.seq (h.screen.view i)).map (q.cut.incl ▷ₐ a)).range := by
  rw [render_def i hp, render_def i hp, Atom.focus_second _ hx.scale.exact,
    usher_sup _ (hp.scale i).exact, ← usher_pull _ (hp.scale i).exact,
    ← usher_range (p.pane i) (hp.scale i).exact]
  rfl

omit hp hx

private def ampAI (B X : S) :
    AI ((tLeft X).seq (tLeft B)) ((tLeft B).seq (tLeft X)) :=
  ⟨cross B X, fun f => cross_nat (aid B) (aid X) f⟩

private theorem amp_mask (d : Deal x y M) (k j) (B : S) {Ω : M} (m : Finpartition Ω) :
    amp B (d.mask k j m) =
    meet (fun a : m.parts =>
      (x.wire k ◁ₐ B ◁ₐ regProj (y.wire j) a).pull (amp B (d.ker k j a))) := by
  change usher (ampAI B (x.wire k)) (meet _) = _
  rw [usher_meet _ (tLeft_exact _)]
  exact congrArg meet (funext fun a => usher_pull _ (tLeft_exact _) (regProj _ a) _)

include hp hx

private theorem render_amp_mask (d : Deal x y M) (j) (B : S) {Ω : M} (m : Finpartition Ω) :
    p.render i (amp B (d.mask (p.idx i) j m)) =
    meet (fun a : m.parts =>
      ((h.w.seq (h.screen.view i)).map (B ◁ₐ regProj (y.wire j) a)).pull (p.link d i j a B)) := by
  simp only [amp_mask, render_meet i hp hx, render_pull i hp hx, link]

end Port

theorem Overlap.render [TensorMeasured S]
    {z : Hall S} {h : Landing S} {d : Deal x y M} {d' : Deal z y M} {e : Booth z}
    {p : Port x h} {q : Port z h} (g : Overlap d d' e p q)
    (hx : x.Good) (hz : z.Good)
    (i j) {Ω : M} (m : Finpartition Ω) (r : Program (y.wire j)) (hb : len S r.bat = 1) :
    p.render i (r.second (d.mask (p.idx i) j m)) =
    q.render i (r.second (d'.mask (q.idx i) j m)) := by
  rw [Port.render_second i g.left hx, Port.render_second i g.right hz,
    Port.render_amp_mask i g.left hx, Port.render_amp_mask i g.right hz]
  simp only [g.eq _ _ _ _ hb]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
