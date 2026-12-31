module

public import OAI.NumberTheory.Langlands.OpWire
public import OAI.NumberTheory.Langlands.AbelOp
public import OAI.NumberTheory.Langlands.UFrame.RankedSquare
import OAI.NumberTheory.Langlands.FunctorExt

/-! Moving ranked ultraproducts through the opposite. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame.Retro

open scoped Ac

universe u

variable {I : Type u} (U : UFrame I) (C : Ac.{u}) [Serre.Available.{u}]
    [Tensor C] [Abel C] [Measured C] [TensorMeasured C]

local notation "P" => U.ranked (fun _ => C)
local notation "Q" => U.ranked (fun _ => C.op)

@[instance_reducible]
def cross : TFun (P).Seq.op (Q).cat :=
  (Q).intoT (fun i => ((P).evalT i).op) (fun X => (P).ok_eval X.unop)

theorem cross_exact : (cross U C).Exact :=
  (Q).into_exact _ _ (Filter.Eventually.of_forall fun i =>
    (AF.exact_op _).mpr ((P).eval_exact i))

@[instance_reducible]
def reverse : TFun (P).Seq (Q).cat.op := (cross U C).op

theorem reverse_exact : (reverse U C).Exact :=
  fun _ _ _ _ _ h => ShortExactA.op_iff.mpr (cross_exact U C (ShortExactA.op_iff.mpr h))

theorem inverts : (reverse U C).Inverts (P).negligible.Weak :=
  Serre.inverts (reverse_exact U C) fun X h =>
    elen_faithful (Q).cat (cross U C X.op) h

@[instance_reducible]
def liftRev : TFun (P).cat (Q).cat.op :=
  (P).descT (reverse U C) (inverts U C)

theorem liftRev_exact : (liftRev U C).Exact :=
  (P).desc_exact _ _ (reverse_exact U C)

@[instance_reducible]
def route : TFun (P).cat.op (Q).cat := (liftRev U C).op

theorem route_scales : (route U C).Scales 1 where
  nonneg := zero_le_one
  exact _ _ _ _ _ h := ShortExactA.unop_iff.mpr
    (liftRev_exact U C (ShortExactA.unop_iff.mpr h))
  len_mul X := by rw [one_mul]; rfl

theorem route_q_map {X Y : (P).Seq.op} (f : Mor X Y) :
    (route U C).map ((P).q.op.map f) = (cross U C).map f :=
  (P).desc_q_map _ (inverts U C) f.unop

theorem route_map (X Y : (P).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (route U C).map ((P).map X Y f).op =
      (Q).map (route U C Y.op) (route U C X.op) (fun i => (f i).op) :=
  (P).desc_map _ (inverts U C) X Y f

theorem route_q_sub {X : (P).Seq.op} (s : Sb X) :
    (route U C).sub ((P).q.op.sub s) = (cross U C).sub s := by
  rw [← ((P).q.exact_op.mpr (P).q_exact).seq_sub]
  exact congrArg Mor.range (route_q_map U C s.incl)

theorem route_sub (X : (P).cat) (s : ∀ i, Sb (X.rep i)) :
    (route U C).sub ((P).sub X s).op =
      (Q).sub (route U C X.op) (fun i => (s i).op) := by
  let s' := (P).rawSub X s
  refine (congrArg (route U C).toAF.sub ((P).q_exact.op_sub s')).trans ?_
  refine (route_q_sub _ _ s'.op).trans ?_
  refine ((Q).into_sub (fun i => ((P).eval i).op)
    (fun Y => (P).ok_eval Y.unop) s'.op).trans ?_
  exact (Q).sub_congr _ fun i =>
    (((P).eval_exact i).op_sub s').symm.trans (congrArg Sb.op ((P).eval_rawSub X s i))

theorem diag_route :
    (U.rankedDiagT C).op.seq (route U C) = U.rankedDiagT C.op := by
  have h : (U.rankedDiagT C).op.Strict := ⟨fun _ _ => IsoA.isRefl_refl _, IsoA.isRefl_refl _⟩
  have k : (route U C).Strict := ⟨fun _ _ => IsoA.isRefl_refl _, IsoA.isRefl_refl _⟩
  refine (h.seq k).ext (U.rankedDiagT_strict _) (AF.hext (fun _ => rfl) ?_)
  intro X Y f
  exact heq_of_eq (route_map U C (U.rankedDiagT C Y.unop) (U.rankedDiagT C X.unop)
    (fun _ => f.unop))

variable {N : Ac.{u}} [Tensor N] (F : TFun N C)

@[instance_reducible]
def square : WireSquare (U.constant F).op (U.constant F.op) where
  emb := route U C
  scales := route_scales ..
  iso := (TI.refl (U.constant F.op)).copyEnds (by
    change U.constant F.op = (F.op.seq (U.rankedDiagT C).op).seq (route U C)
    rw [TFun.seq_assoc, diag_route]) rfl

theorem square_cut {X : N} (s : I → Sb (F X)) :
    (square U C F).cut (X := X.op) ((P).sub (U.constant F X) s).op =
      (Q).sub (U.constant F.op X.op) (fun i => (s i).op) := by
  erw [WireSquare.cut_apply]
  exact (Mor.aid_push _).trans (route_sub _ _ _ _)

end OAI.NumberTheory.Langlands.UFrame.Retro
