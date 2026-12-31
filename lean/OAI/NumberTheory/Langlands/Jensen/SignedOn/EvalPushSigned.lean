module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalPushShear
public import OAI.NumberTheory.Langlands.Jensen.MarkOn
import OAI.NumberTheory.Langlands.JensenMarks

/-!
# Positive sign under evaluated window pushforward
-/

public section

namespace OAI.NumberTheory.Langlands.Jensen.SignedOn

open scoped Ac
open ArithmeticIntersections Rack BLine

variable {R : Arith} [LMS.RevalueAPI.{0}]
    {v : R.Place} {e : v.Eval} {A B : Row R.B}
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {U : Set (BLine K)} {g : Gens e.system K}
    {x : K → e.system A} {y : K → e.system B}

lemma eval_push (hx : SignedOn e.system U g .pos x) (hU : IsOpen U)
    (f : Mor A.bdl.obj B.bdl.obj)
    (h : ∀ z, pt z ∈ U → ∃ t ≥ 0, ∃ X, x z = e.pt (v.grow 0 t A.bdl X) ∧
      y z = e.pt (v.grow 0 t B.bdl (((v.reduce 0 t).map f).push X))) :
    SignedOn e.system U g .pos y := by
  apply (of_sum (x := x) (a := A.bdl_same B) ?_).2
  have h0 := hx.sum (A.bdl_same B) (.const (BT.shift 0 0))
  apply (h0.sup (h0.act (.shear _ f))).congr hU
  intro z hz
  obtain ⟨t, ht, X, hxz, hyz⟩ := h z hz
  rw [hxz, hyz]
  exact (e.push_shear 0 t A B f X ht).symm

end OAI.NumberTheory.Langlands.Jensen.SignedOn
