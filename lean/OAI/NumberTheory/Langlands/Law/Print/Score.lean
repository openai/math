module

public import OAI.NumberTheory.Langlands.Law.Plate
public import OAI.NumberTheory.Langlands.Law.Pack

/-!
# Score of a pencil kernel or image
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law.Print

open scoped Ac


open Ink Plate

variable {K : Ac.{0}} [Tensor K] [Abel K] [Measured K]
  {p : Bench K → Prop} {P Q R : Bench K} {X : P.H}
  {ι κ : Type} [Fintype ι] [Fintype κ]

def bit {C : Ac} [Abel C] {Y : C} (f : Mor Y Y) : Bool → Sb Y
  | false => f.ker
  | true => f.range

theorem map_bit {C D : Ac} [Abel C] [Abel D] {Y : C} {F : AF C D} (h : F.Exact)
    (f : Mor Y Y) (v : Bool) :
    F.sub (bit f v) = bit (F.map f) v := by
  cases v
  · exact h.sub_ker _
  · exact h.sub_range _

theorem bit_push {C : Ac} [Abel C] {Y Z : C} (e : IsoA Y Z) {f : Mor Y Y} {g : Mor Z Z}
    (comm : f ≫ₐ e.hom = e.hom ≫ₐ g) (v : Bool) :
    e.hom.push (bit f v) = bit g v := by
  cases v <;> simp only [bit]
  · rw [← e.hom_monic.ker_seq, comm, Mor.ker_seq, e.hom_epic.push_pull]
  · rw [← Mor.range_seq, comm, e.hom_epic.range_seq]

variable (v : Bool) {Y : K} (a : Option ι → Mor Y Y) (x : Letters ι X)

abbrev panelCut : Sb (P.S X Y) := bit (eval P.S.toBiAF x a) v

def score (V : Sb X) : ℝ := rk (panelCut v a x ⊓ cyl P.S Y V)

theorem score_top : score v a x ⊤ = rk (panelCut v a x) := by
  simp [score, cyl]

theorem score_image : score true a x ⊤ = (len P.H).rk (eval P.S.toBiAF x a) :=
  score_top ..

variable (F : ActionA.ModFun P.S Q.S)

theorem panelCut_push (h : F.Exact) :
    (F.move X Y).hom.push (panelCut v a (fun i => F.map (x i))) =
      F.sub (panelCut v a x) := by
  unfold panelCut
  rw [map_bit h]
  refine bit_push _ ?_ _
  unfold eval
  rw [Mor.sum_seq, AF.map_sum, Mor.seq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← F.natural]
  cases i
  · rw [adjoin, adjoin, AF.map_aid]
  · rfl

theorem cyl_push (h : F.Exact) (V : Sb X) :
    (F.move X Y).hom.push (cyl Q.S Y (F.sub V)) = F.sub (cyl P.S Y V) := by
  unfold cyl
  rw [← V.range_incl, h.sub_range, (Q.meas.right_exact Y).sub_range,
    ← Mor.range_seq]
  change (Q.S.map (F.map _) _ ≫ₐ _).range = _
  rw [F.natural, (F.move _ _).hom_epic.range_seq, ← h.sub_range,
    (P.meas.right_exact Y).sub_range]
  rfl

theorem map_score {r : ℝ} (h : F.toAF.Scales r) (V : Sb X) :
    score v a (fun i => F.map (x i)) (F.sub V) = r * score v a x V := by
  unfold score
  rw [Sb.rk_eq, ← Length.sb_push_monic _ (F.move X Y).hom_monic,
    (F.move X Y).hom_monic.push_inf, panelCut_push v a x F h.exact,
    cyl_push F h.exact, ← h.exact.sub_inf, h.sb_mul]
  rfl

theorem act_score (b : BExt P Q) (V : Sb X) :
    score v a (b.act x) (b.sub V) = score v a x V :=
  (map_score v a x b.toModFun b.scales V).trans (one_mul _)

theorem act_top (b : BExt P Q) :
    score v a (b.act x) ⊤ = score v a x ⊤ := by
  simpa using act_score v a x b ⊤

end OAI.NumberTheory.Langlands.Law.Print
