module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Input

/-! Triangular criterion for the repetition functor. -/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

variable {K : Type} [Field K] {T : Thermal K}

private lemma gate_trans {A B C : Lab kit} (e : A.Gate B) (f : B.Gate C) :
    gate (e.trans f) = (gate e).trans (gate f) := reg.map_seq e f

lemma Model.finiteReg_triangular [PolygonAPI] (M : Model T)
    {A B : Lab finiteKit} (e : Lab.Gate (A.prod B) (A.prod B))
    (he : ∀ x y, (e (x,y)).1 = x) (t : ℝ) :
    let z := M.sys.act (finiteReg.mulIso A B)
      (M.sys.mul (M.square (finiteReg.row A) t) 0)
    M.sys.act (finiteReg.iso e) z = z := by
  let v := replica.mul A B
  let e' := v.trans ((replica.gate e).trans v.symm)
  have he' (x y) : (e' (x,y)).1 = x := by
    apply replica.read_ext
    intro i
    change replica.read i (v.symm (replica.gate e (v (x,y)))).1 = _
    simpa [v] using he (replica.read i x) (replica.read i y)
  let z := M.sys.act (joinIso (replica A) (replica B))
    (M.sys.mul (M.square _ t) 0)
  have h : M.sys.act (gate e') z = z := M.polyLaw.triangular e' he' _
  have comm : v.trans (replica.gate e) = e'.trans v := by
    apply Lab.Gate.ext
    intro x
    exact (v.apply_symm_apply _).symm
  have lift : M.sys.act (finiteReg.mulIso A B)
      (M.sys.mul (M.square (finiteReg.row A) t) 0) = M.sys.act (gate v) z :=
    M.sys.act_trans (joinIso (replica A) (replica B)) (gate v) _
  dsimp only
  rw [lift]
  change M.sys.act (gate (replica.gate e)) (M.sys.act (gate v) z) = M.sys.act (gate v) z
  rw [← M.sys.act_trans, ← gate_trans, comm, gate_trans, M.sys.act_trans, h]

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
