module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws
public import OAI.NumberTheory.Langlands.WireModel
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic

/-!
# The two categories as product wire models
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

open WireSys

section present
variable {N M : Ac.{0}} [Tensor N] [Tensor M] [Abel M] [Measured M] [TensorMeasured M]
    {S T : WireSys N} {F : TFun N M} (d : F.SubquotDense)
    (f : S.Emb T) (g : F.wireSys.Emb T) (h : f.range = g.range)

/-- Reading against equal ranges gives a model. -/
@[implicit_reducible]
def present : S.Model where
  cat := M
  wire := F
  dense := d
  cut := f.liftThrough g h.le
  surjective := by
    intro X q
    obtain ⟨p,r⟩ := h.ge (X := X) ⟨q,rfl⟩
    exact ⟨p,g.injective ((f.app_liftThrough g h.le p).trans r)⟩

theorem present_read {X} (p : Sb (F X)) :
    f ((present d f g h).read p) = g p := by
  let k := present d f g h
  exact (f.app_liftThrough g h.le (k.read p)).symm.trans (congrArg (fun q => g q) (k.cut_read p))

end present

namespace Scene.Good

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    {L : T.Level} {a : Mode}

variable {S : Scene y L a} (h : S.Good)

@[implicit_reducible]
def generic : (T.stages (fun _ : J => L)).sys.Model :=
  present (F := S.F.seq S.R.genT) h.generates.generic (T.stages _).incl S.emb (by
    ext X p
    simp
    exact (h.shows p).symm)

theorem generic_read {X} (p : (S.bundle X).Cut) :
    (h.generic.read p).val = S.see p := by
  change (T.stages _).incl (h.generic.read p) = S.emb p
  exact present_read ..

def chair : S.seat.wire.wireSys.Emb (T.prod J) :=
  S.emb.comp (WireSquare.cut (a := S.F.seq S.R.genT)
    ⟨S.seat.g,S.seat.gi,h.seat.scales⟩)

variable [T.ProductLaws]
    {I : Type} [Finite I] (f : I ↪ J) (r : ∀ j, j ∈ Set.range f ↔ j ≠ y)

@[implicit_reducible]
def horizontal : (T.stages (fun _ : I => L)).sys.Model :=
  present (F := S.seat.wire) h.seat.dense ((T.reindex f).comp (T.stages _).incl)
    h.chair (by
      ext X p
      change (∃ q : (T.stages (fun _ : I => L)).sys.pred X, T.reindex f q.val = p) ↔
        (∃ u, S.see (S.seat.cut u) = p)
      rw [h.horizon]
      constructor
      · rintro ⟨q,rfl⟩
        exact ⟨(T.reindex_mem_stages f (fun _ => L) q.val).mpr q.2,
          (ProductLaws.reindex_iff f _).mp ⟨_,rfl⟩ y (by simp [r])⟩
      · rintro ⟨a,b⟩
        obtain ⟨q,rfl⟩ := (ProductLaws.reindex_iff f p).mpr (fun j hj => by
          rw [r,not_ne_iff] at hj
          rwa [hj])
        exact ⟨⟨q,(T.reindex_mem_stages f (fun _ => L) q).mp a⟩,rfl⟩)

theorem horizontal_read {X} (p : Sb (S.seat.wire X)) :
    T.reindex f ((h.horizontal f r).read p).val = S.see (S.seat.cut p) := by
  change ((T.reindex f).comp (T.stages _).incl) ((h.horizontal f r).read p) = h.chair p
  exact present_read ..

end Scene.Good
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
