module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pose
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pocketlet.Shrink
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Refit
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.TransplantActual
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Implant measurements
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

universe u u'

variable {S E R : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
    [Tensor R] [Abel R] [Measured R]
    {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}


namespace Pose

variable {t : Tax R S} {v : Venue.{u} d r} {w : Venue.{u'} d r} {s : Pocketlet T r}
    {bank : Bank R} {M : Type}
    (X : Mint t (s.shrink v)) (Y : Mint t (s.shrink w))
    (g : Booth X.lodge.down) (h : Booth Y.lodge.down)

/-- Extract a slot from a mint. -/
abbrev extract (j : X.ix) : Slot t v :=
  ⟨X.idx j, X.wire j, X.twist j⟩

/-- Every slot occurs in the mint. -/
def Implanted (x : Pose t v) (X : Mint t (s.shrink v)) : Prop :=
  ∀ i, ∃ j, x.slot i = extract X j

/-- Pose a mint-booth. -/
abbrev make : Pose t v where
  shape := g.shape
  slot i := extract X (g.idx i)
  price := g.price
  edge := g.edge
  move := g.move

lemma make_implanted : (make X g).Implanted X :=
  fun i => ⟨g.idx i, rfl⟩

lemma make_compare : (make X g).compare = g.station.compare := rfl

lemma make_good (hg : g.Good) : (make X g).Good :=
  ⟨hg.projects, hg.edge⟩

lemma booth_good (hX : X.lodge.down.Good) (p : (make X g).Good) : g.Good :=
  g.good hX p.projects p.edge

lemma station_good_of_make (hg : g.Good) : (make X g).station.Good :=
  good_of_atCap (i := X.lodge.down.insert) hg

variable {c : Deal v.hall w.hall M} {e : Deal X.lodge.down Y.lodge.down M}

lemma make_paired (sw : X.Swivels Y e (s.deal c)) :
    (make X g).Paired (make Y h) (imprint g h e) c where
  test i j := sw.test (g.idx i) (h.idx j)
  mass i j := funext (sw.mass (g.idx i) (h.idx j))

section

lemma make_quotes {χ : v.cat → ℝ} {K} :
    Quotes bank (make X g).station χ K ↔ Quotes bank g.station χ K :=
  Refit.quotes_iff g.station (make X g).cap (make_compare X g)

lemma make_quoted {χ : v.cat → ℝ} :
    (make X g).Quoted bank χ ↔ Currency.Quoted g.station bank χ :=
  exists_congr fun _ => make_quotes X g

lemma make_cquoted {χ : v.cat → ℂ} :
    (make X g).CQuoted bank χ ↔ Currency.CQuoted g.station bank χ :=
  and_congr (make_quoted X g) (make_quoted X g)

variable [GeneralizedBooleanAlgebra M] {Ω : M} (k : Imprint g.station.wire h.station.wire M)

lemma make_read {χ : v.cat → ℝ} {ψ : w.cat → ℝ} {z : ℝ} :
    Reading (make X g).station (make Y h).station k bank Ω χ ψ z ↔
    Reading g.station h.station k bank Ω χ ψ z :=
  Refit.read_iff g.station h.station k (make X g).cap (make Y h).cap
    (make_compare X g) (make_compare Y h)

lemma make_color {χ : v.cat → ℂ} {ψ : w.cat → ℂ} {z : ℂ} :
    ColorReading (make X g).station (make Y h).station k bank Ω χ ψ z ↔
    ColorReading g.station h.station k bank Ω χ ψ z :=
  Refit.color_iff g.station h.station k (make X g).cap (make Y h).cap
    (make_compare X g) (make_compare Y h)

end

variable {X Y}
    {x : Pose t v} {y : Pose t w} {k : Imprint x.wire y.wire M}

theorem Implanted.exists_make (p : x.Implanted X) :
    ∃ g, x = make X g := by
  rcases x with ⟨shape,slot,price,edge,move⟩
  change ∀ i, ∃ j, slot i = extract X j at p
  choose idx b using p
  have e := funext b
  subst slot
  exact ⟨⟨shape,idx,price,edge,move⟩, rfl⟩

theorem Implanted.exists_cquoted (p : x.Implanted X)
    (hx : x.Good) (hX : X.lodge.down.Good)
    {χ : v.cat → ℂ} (qx : x.CQuoted bank χ) :
    ∃ g : Booth X.lodge.down, g.Good ∧ Currency.CQuoted g.station bank χ := by
  obtain ⟨g,rfl⟩ := p.exists_make
  exact ⟨g, booth_good X g hX hx, (make_cquoted X g).mp qx⟩

theorem Paired.unique (scale : (t.toAF.seq F).Scales 1)
    (h : x.Paired y k c) {l} (hl : x.Paired y l c) :
    k = l := by
  have hm : k.mass = l.mass := by
    funext i j
    exact (h.mass i j).trans (hl.mass i j).symm
  have hf : k.ker = l.ker := by
    funext i j ω
    have a := (h.test i j ω).symm.transport.symm.trans (hl.test i j ω).symm.transport
    rw [Tax.liftCut, Tax.liftCut, IsoA.pull_eq_push, IsoA.pull_eq_push,
        F.sub_push_of_monic (IsoA.inv_monic _), F.sub_push_of_monic (IsoA.inv_monic _),
        ← t.scale.exact.seq_sub, ← t.scale.exact.seq_sub] at a
    exact scale.faithful_one.sub_injective ((F.iso _).inv_monic.push_injective a)
  cases k; cases l; exact congrArg₂ _ hf hm

variable [TensorMeasured R] [QuantAPI] [GeneralizedBooleanAlgebra M]

/-- Read at implanted grids using the ink of the implanting deal. -/
theorem Paired.reading (p : x.Paired y k c)
    (ix : x.Implanted X) (iy : y.Implanted Y) (sw : X.Swivels Y e (s.deal c))
    (he : e.Good bank) (ha : e.Accounts bank)
    (hx : x.Good) (hy : y.Good) {χ : v.cat → ℂ} {ψ : w.cat → ℂ}
    (qx : x.CQuoted bank χ) (qy : y.CQuoted bank ψ) (Ω : M) :
    ColorReading x.station y.station k bank Ω χ ψ (e.ink bank Ω χ ψ) := by
  obtain ⟨g,rfl⟩ := ix.exists_make
  obtain ⟨h,rfl⟩ := iy.exists_make
  rw [p.unique he.left.scale (make_paired X Y g h sw), make_color]
  exact reading_ink he ha (booth_good _ _ he.left hx) (booth_good _ _ he.right hy)
    ((make_cquoted X g).mp qx) ((make_cquoted Y h).mp qy) Ω

end Pose

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
