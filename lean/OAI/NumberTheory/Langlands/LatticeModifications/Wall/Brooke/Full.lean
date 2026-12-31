module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Hull
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Buoy
import OAI.NumberTheory.Langlands.AG.Separated

/-!
# Hull over payload
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Brooke

lemma cancel_proper {k : Type} [Field k] [ChartedAPI k] {X Y Z : Space k}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hx : Charted X) (hy : Charted Y) (hz : Charted Z)
    (hg : PQPProper g) (h : PQPProper (f ≫ g)) : PQPProper f :=
  let s := pb.isPullback (f ≫ g) g
  have hh := PQPProper.of_closedImm hx (hx.pullback hy hz s) (hg.separated.graph (f := f) rfl)
  hh.comp (h.base s)

variable {R : Roster} {S : Shape R}
variable {O : Layer S}

lemma hull_size [ChartDimAPI R.k] [Sound R] [MiniEtaleAPI R.k] [NeZero O.level]
    (ho : O.Valid) : (hull O).GoodSize (O.fdim S.dim) :=
  ⟨ho,ho.charted,sp_dim ho⟩

namespace Hull

variable [ChowBM R.k] [Biv (Space R.k)] {P : Payload R.k}

/-- Product hull with chosen model of the rectangle on special fibres. -/
abbrev product (A : Hull O) (P : Payload R.k) {Z : Space R.k}
    {a : Z ⟶ A.F} {b : Z ⟶ P.space} (r : Rect a b) : Hull O where
  X := A.X ×ₛ P.space
  F := Z
  base := prod.fst .. ≫ A.base
  sp := a ≫ A.sp
  i := prod.lift (a ≫ A.i) b
  pb := (rect_factor (prod.isPullback ..) r rfl rfl).paste_horiz A.pb

abbrev quay (O : Layer S) (P : Payload R.k) : Hull O :=
  (hull O).product P (prod.isPullback ..)

variable [ChartChow R.k] [Good (pt R.k)]

structure Full (A : Hull O) (p : A.X ⟶ Quay O P) : Prop extends A.GoodSize (D O P) where
  payload : P.Valid
  proper : PQPProper p
  fst : p ≫ prod.fst .. = A.base
  iso : IsoAbove p (quay O P).generic

variable {A : Hull O} {Z : Space R.k} {a : Z ⟶ A.F} {b : Z ⟶ P.space}
variable [Sound R] [ChartDimAPI R.k] [NeZero O.level]

lemma GoodSize.product (ha : A.GoodSize (O.fdim S.dim)) (hp : P.Valid)
    (r : Rect a b) :
    (A.product P r).GoodSize (D O P) where
  layer := ha.layer
  charted := load_charted hp (prod.isPullback ..) ha.charted
  special := load_dim hp r ha.fibre ha.special (add_d ..)

lemma full_product (ha : A.GoodSize (O.fdim S.dim)) (hp : P.Valid)
    (h : PQPProper A.base) (hi : IsoAbove A.base O.generic)
    (r : Rect a b) :
    (A.product P r).Full (cross P A.base) where
  toGoodSize := ha.product hp r
  payload := hp
  proper := h.base (cross_pb P A.base)
  fst := rfl
  iso := hi.base (cross_pb P A.base)

variable [MiniEtaleAPI R.k]

lemma quay_size (ho : O.Valid) (hp : P.Valid) :
    (quay O P).GoodSize (D O P) :=
  (hull_size ho).product hp _

variable {p : A.X ⟶ Quay O P}

lemma Full.total_dim (h : A.Full p) : DimLE A.X (D O P + 1) :=
  h.toGoodSize.dim (quay_size h.layer h.payload) h.fst h.iso (quay_dim h.layer h.payload)

variable [ECyAPI R.k]

lemma Full.push (h : A.Full p) :
    Function.Bijective (ECy.push p (n := D O P + 1)) ∧
      ∀ z : ECy A.X (D O P + 1), (ECy.push p z).Effective → z.Effective :=
  h.toGoodSize.push_top (quay_size h.layer h.payload) h.fst h.proper h.iso
    (quay_dim h.layer h.payload)

variable [Orientation R.k] [Gauge R]

omit [MiniEtaleAPI R.k] in
lemma dry_product (ha : A.GoodSize (O.fdim S.dim)) (da : DimLE A.X (O.fdim S.dim + 1))
    (hp : P.Valid) (r : Rect a b) (z : ECy A.X (O.fdim S.dim + 1)) :
    (A.product P r).dry (D O P) (load P (prod.isPullback ..) _ z) =
      load P r (D O P) (A.dry _ z) := by
  have t : IsPullback a (A.product P r).i A.i (prod.fst ..) :=
    rect_factor (prod.isPullback ..) r rfl rfl
  rw [dry, ← op_base_tick t rfl]
  exact cap_load hp (prod.isPullback ..) r t rfl ha.charted ha.fibre A.rep
    da ha.special (add_dt ..) (add_d ..) (A.degree _) z

/-- Normalized total cycle. -/
structure Holds (A : Hull O) (p : A.X ⟶ Quay O P) (z : ECy A.X (D O P + 1)) :
    Prop extends A.Full p where
  norm : ECy.push p z = O.cargo P

lemma holds_product (ha : A.GoodSize (O.fdim S.dim)) (hp : P.Valid)
    (h : PQPProper A.base) (hi : IsoAbove A.base O.generic)
    {z : ECy A.X (O.fdim S.dim + 1)} (hz : ECy.push A.base z = O.streamWater)
    (r : Rect a b) :
    (A.product P r).Holds (cross P A.base) (load P (prod.isPullback ..) _ z) ∧
      (A.product P r).dry (D O P) (load P (prod.isPullback ..) _ z) =
        load P r (D O P) (A.dry _ z) := by
  have db := space_dim ha.layer
  have da := ha.dim (hull_size ha.layer) (f := A.base) rfl hi db
  refine ⟨⟨full_product ha hp h hi r, ?_⟩, dry_product ha da hp r z⟩
  exact (push_load hp (prod.isPullback ..) (prod.isPullback ..) (cross_pb P A.base) rfl
      ha.layer.charted ha.charted h db da (add_dt ..) z).trans (congrArg _ hz)

lemma Holds.transmit {B : Hull O} {q : B.X ⟶ Quay O P}
    {z : ECy A.X (D O P + 1)} {w : ECy B.X (D O P + 1)}
    (ha : A.Holds p z) (hb : B.Holds q w)
    {f : A.X ⟶ B.X} (e : f ≫ q = p)
    {g : A.F ⟶ B.F} (l : g ≫ B.sp = A.sp)
    (e' : g ≫ B.i = A.i ≫ f) :
    PQPProper g ∧ ECy.push g (A.dry _ z) = B.dry _ w := by
  have hf : PQPProper f :=
    cancel_proper ha.charted hb.charted (quay_charted hb.layer hb.payload)
      hb.proper (by rw [e]; exact ha.proper)
  have he : ECy.push f z = w :=
    hb.toFull.push.1.1 (by rw [← ECy.push_comp hf hb.proper,e,ha.norm,hb.norm])
  rw [← he]
  exact push_dry ha.toGoodSize hb.toGoodSize hf
    (by rw [← hb.fst,← Category.assoc,e,ha.fst]) l e' _

end Hull
end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
