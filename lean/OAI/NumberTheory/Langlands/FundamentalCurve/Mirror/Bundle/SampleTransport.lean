module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Lens.SampleLens
public import OAI.NumberTheory.Langlands.ED.Code.Coordinates.CoordinateReflect

/-!
# Descent of sample data
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED ED.Torsion ED.Code
open scoped Ac Space Matrix

open Down Spindle Hull Sample

variable {C D : Ac.{0}} {G : AF C D} [Space C] [Space D]
variable {X : C} {Y : D} (x : Lens G X Y) {n : Type}

namespace Bundle

/-- Bundle data through a Lens. -/
structure Through (a : Bundle n X) (b : Bundle n Y) : Prop where
  scalar : x.Scalar
  t : a.T = b.T
  f {p} (hp : p ≠ 0) (s) : x.send x (a.F p s) = b.F p s
  v (s) : x.send x (a.V s) = b.V s

variable [Division] [TorsionData]

lemma reflect_coordinates [Phases] (hm : G.Faithful) (hs : x.Scalar)
    {a : Marker.Frames n X} {b : Marker.Frames n Y}
    (h : Coordinates b) (he : ∀ p, p ≠ 0 → ∀ s, x.send x (a p s) = b p s) :
    Coordinates a :=
  h.reflect (x.algebraHom hs) (x.send_injective x hm) he

variable [Fintype n] {x} {a : Bundle n X} {b : Bundle n Y}

lemma Through.valid [Abel C] [Abel D] [Phases] (h : Through x a b) (hm : G.Faithful)
    (hb : b.Valid) : a.Valid where
  symm := h.t.symm ▸ hb.symm
  coordinates := reflect_coordinates x hm h.scalar hb.coordinates (fun _ => h.f)
  iso hp s := x.unsend_iso x hm ((h.f hp s).symm ▸ hb.iso hp s)
  v_iso s := x.unsend_iso x hm ((h.v s).symm ▸ hb.v_iso s)
  deck s l hl := x.send_injective x hm (by rw [x.send_smul h.scalar, h.v,h.v,h.t,hb.deck s hl])

variable [Abel C] [Abel D] {J : Type} [Fintype J]

lemma read_cut (hG : G.Exact) (hs : x.Scalar)
    {f : P → Mor X X} {g : P → Mor Y Y} (he : ∀ s, x.send x (f s) = g s)
    {v : J → Mor X X} {w : J → Mor Y Y} (hv : ∀ j, x.send x (v j) = w j)
    (d u t) :
    (x.col (Col.num J)).cut (read (Col.copies J X) f d u v t).range =
      (read (Col.copies J Y) g d u w t).range := by
  let i := Fin d.toNat
  let l := x.amplify (Pack.biproPack X i) (Pack.biproPack Y i)
  have incl (k : i) : x.send l (bipro.incl (fun _ => X) k) = bipro.incl (fun _ => Y) k :=
    x.send_amplify_inc (Pack.biproPack X i) (Pack.biproPack Y i) k
  have col (s) : l.send x (column f d u s) = column g d u s := by
    refine bipro.ext_out (fun k => ?_)
    rw [← incl, ← x.send_seq, incl,column,column,bipro.incl_desc,bipro.incl_desc,
      x.send_smul hs,he]
  rw [l.cut_range _ hG]
  refine congrArg Mor.range ((Col.copies J Y).ext_in (fun j => ?_))
  rw [Sample.read,Sample.read,Pack.lift_proj,← x.send_copies_proj, ← Lens.send_seq,
    Pack.lift_proj,l.send_seq x, col,hv]

lemma Through.scan (h : Through x a b) (hG : G.Exact)
    (q : Query n J) (hp : q.p ≠ 0) :
    (x.col (Col.num J)).cut (a.scanner J q) = b.scanner J q := by
  unfold scanner map twistAt
  rw [h.t]
  exact read_cut hG h.scalar (h.f hp) (fun _ => h.v _) _ _ _

lemma Through.copiesThrough (h : Through x a b) (hG : G.Exact) (T) :
    CopiesThrough T G x.i.hom a.scanner b.scanner := by
  intro _ _ q hq
  rw [← x.col_encol]
  exact h.scan hG q hq.ne

end Bundle

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
