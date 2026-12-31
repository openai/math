module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Voice.Stamp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Flat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Scroll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair

/-!
# A bank of stamps on disjoint chairs
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m n d : Machine D.P} {E F G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}

abbrev pick {ι : Type} (i : ι) : Unit ↪ ι := ⟨fun _ => i,fun _ _ _ => rfl⟩

namespace Voice.Stamp

variable {q l : ℝ} (s : V.Stamp q l) {B : Shape} (f : B.pos ↪ A.pos)

abbrev bank : Loom D.P A :=
  ⟨B, fun i => s.x.plug ((pick i).trans f)⟩

lemma separate : Separate (s.bank f) := by
  intro i j _ _ h
  exact f.injective h

lemma queries : D.L.queries (s.bank f) = M.entry f := by
  classical
  refine Matrix.ext fun i j => ?_
  change D.L.query (s.x.plug ((pick j).trans f)) i () = _
  rw [D.L.query_plug,s.query,M.mul_eye]; rfl

lemma diag : D.L.diag (s.bank f) = (q+1) • M.eye _ := by
  classical
  refine Matrix.ext fun i j => ?_
  rw [D.L.diag_apply]
  erw [s.charge,M.eye_eq,add_comm 1 q]
  by_cases h : i = j <;> simp [h]

lemma individual_bank : D.L.Individual (s.bank f) :=
  ⟨fun _ => s.individual,fun _ => s.fixed⟩

lemma covers (hl : 0 ≤ l) : D.L.Covers (s.bank f) l := fun _ => s.window hl le_rfl

lemma bonus : D.L.bonuses (s.bank f) = 1 :=
  Finset.prod_eq_one (fun _ _ => D.meter.individual s.individual)

lemma sheet_id {Y : M.Sq A.pos} (e : Y.submatrix f f = (q • M.eye _)) :
    D.L.sheetOver (s.bank f) Y = M.eye _ := by
  rw [Meter.sheetOver,s.diag,s.queries,← M.submatrix_eq_mul,e,add_smul,one_smul,
    add_sub_cancel_left]

lemma fare {Y : M.Sq A.pos} (e : Y.submatrix f f = (q • M.eye _)) : D.L.fare (s.bank f) Y = 1 := by
  rw [Meter.fare,s.bonus, one_mul,s.sheet_id f e,Arc.flat_rate]

lemma network (v : V.Regulated) (hn : D.Green n) (f : B.pos ↪ n.A.pos) (hl : 1 ≤ l)
    (e : (D.L.cov n).submatrix f f = (q • M.eye _)) :
    Network (s.bank f) l (fun i => s.cashier v hn ((pick i).trans f)) := by
  refine Network.by_sheet hn hl (fun i => ⟨s.x,s.w,?_,rfl,s.le⟩)
    (s.separate f) (s.sheet_id f e)
  have ec : (D.L.cov n).submatrix ((pick i).trans f) ((pick i).trans f) = q • M.eye _ := by
    change ((D.L.cov n).submatrix f f).submatrix (pick i) (pick i) = _
    rw [e]
    exact congrArg (q • ·) (M.eye_submatrix (pick i).injective)
  change V.Sale s.p (1 + D.cost n (V.col s.p) ((pick i).trans f)) s.w s.x
  erw [Arc.cost,ModeAlg.rent,ModeAlg.var,s.col,M.conjTranspose_eye,M.sandwich_apply,
    M.conjTranspose_eye,M.mul_eye,M.eye_mul,
    ec,map_smul,M.eye_eq,M.tr_one,Fintype.card_unit,Nat.cast_one,smul_eq_mul,mul_one]
  exact s.sale

end Voice.Stamp
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
