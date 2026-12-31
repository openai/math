module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Spyglass
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Obs
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Readings under station extension
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Spyglass

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
variable {b : Base S} {s : Format} {D : TriCat.{0}}
variable {go : AF b.cat.ac D.ac} {x : Station b s} {t : Spyglass x go}

namespace Good

variable (h : t.Good)

theorem bus (t : Spyglass x go) (i) (a) :
    (t.station.seed.run i a).hom =
      t.loc.map (x.seed.run i a).hom ≫ₐ ((t.read i).app (b.w a)).hom := rfl

include h

def obsIso (i) (X : b.cat) (k) :
    IsoA (t.loc (obs (x.screen.view i) X k))
      (obs (t.screen.view i) (go.untri.obj X) k) :=
  ((t.read i).app _).trans
    ((t.screen.view i).sampleIso (h.display.exact.shift X k).some)

lemma zero (i) (a) (k)
    (z : IsZeroA (obs (x.screen.view i) (b.cat.unpack (b.w a)) k)) :
    IsZeroA (obs (t.screen.view i) (D.unpack (go (b.w a))) k) :=
  (t.loc.map_isZero z).of_iso (h.obsIso i _ k).symm

omit h in
lemma move (i B a e) :
    (t.station.move i B a e).hom = t.loc.map (x.move i B a e).hom := by
  let V := B ⊗ₒ a
  let w y := x.seed.run i y
  let r y := (t.read i).app (b.w y)
  let f := (b.insert B a e).hom
  change (t.loc.map (w V).hom ≫ₐ (r V).hom) ≫ₐ
      (t.screen.view i).map (go.map f) ≫ₐ
      (r a).inv ≫ₐ t.loc.map (w a).inv =
    t.loc.map ((w V).hom ≫ₐ (x.screen.view i).map f ≫ₐ (w a).inv)
  have nat : t.loc.map ((x.screen.view i).map f) ≫ₐ (r a).hom =
      (r V).hom ≫ₐ (t.screen.view i).map (go.map f) := (t.read i).natural f
  erw [Mor.seq_assoc, ← Mor.seq_assoc (r V).hom, ← nat, Mor.seq_assoc,
    ← Mor.seq_assoc (r a).hom, IsoA.hom_inv, Mor.aid_seq, AF.map_seq, AF.map_seq]
  rfl

lemma station (hx : x.Good) : t.station.Good where
  projects := h.projects
  scale := hx.scale.seq_one h.scale
  pos a i := ⟨fun k l => h.zero i a k ((hx.pos a i).1 k l),
    fun k l => h.zero i a k ((hx.pos a i).2 k l)⟩
  edge a k n := by
    erw [bus, bus, Mor.seq_assoc, h.matchEdge a k n, ← Mor.seq_assoc,
      ← AF.map_seq, hx.edge a k n, AF.map_seq, Mor.seq_assoc]
    rfl
  insert i B a e U := by
    erw [move, hx.scale.exact.seq_sub t.loc _, hx.scale.exact.seq_sub t.loc _,
      ← h.scale.exact.sub_push, hx.insert]

def back (r : Run t.station) : Run x where
  p := r.p
  env := r.env
  cable := {
    loc := t.loc.seq r.cable.loc
    raw := r.cable.raw
    mu := go.seq r.cable.mu
    bridge := r.cable.bridge
    d := (((t.read s.box).post r.cable.loc).hom).seq (r.cable.d.pre go)
  }

lemma icc {X : b.cat} {a c} (e : x.price.Icc a c X) :
    t.price.Icc a c (go.untri.obj X) :=
  ⟨fun _ z => h.display.high (e.1 z), h.display.low e.2⟩

lemma loss (X : b.cat) :
    t.station.loss (go.untri.obj X) = x.loss X :=
  Finset.sum_congr rfl (fun _ _ =>
    ((len _).iso (h.obsIso s.box X _)).symm.trans (h.scale.len_eq _))

omit h in
lemma image_eq (r : Run t.station) (X) :
    ((back r).cable.d.app X).range = (r.cable.d.app (go X)).range := by
  let e := r.cable.loc.iso ((t.read s.box).app X)
  change (e.hom ≫ₐ r.cable.d.app (go X)).range = _
  erw [Mor.range_seq, e.hom_epic.range, Mor.push_top]
  rfl

omit h in
lemma send (r : Run t.station) (v) :
    (back r).cable.send v = r.cable.send v := by
  erw [Cable.send, Cable.send, bus, AF.map_seq, Mor.seq_assoc (AF.map _ _)]
  rfl

lemma sound {χ} {r : Run t.station} (hr : r.Sound χ) :
    (back r).Sound (χ ∘ go.untri.obj) where
  charge := by intro _ _ _ e; exact hr.charge (e.map h.display.exact)
  charge_bound X := by rw [← h.display.mass]; exact hr.charge_bound _
  battery := hr.battery
  loc := h.scale.seq_one hr.loc
  raw := hr.raw
  cohom := by intro _ _ _ _ _ e; exact hr.cohom (h.display.exact e)
  bound X := by rw [← h.display.mass]; exact hr.bound (go.untri.obj X)
  value e := hr.value (h.icc e)
  defect e := by rw [image_eq, ← h.loss]; exact hr.defect (h.icc e)
  kernel v := by rw [send]; exact hr.kernel v
  amplify U e := hr.amplify U e

public theorem valid (hx : x.Good) : t.Valid where
  stationGood := h.station hx
  run r hr := ⟨back r, rfl, h.sound hr, fun _ _ => rfl⟩

end Good
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Spyglass
