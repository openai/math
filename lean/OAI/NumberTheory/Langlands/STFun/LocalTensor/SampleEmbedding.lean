module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalRows
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSystem
public import OAI.NumberTheory.Langlands.FBLMSSample
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.FormalEval

/-!
# Evaluated arithmetic as a subsystem on formal bundles

Let a local tensor passage from the torsion category at v to a scalar
local category sample a particular evaluation. Then completed arithmetic
lattices for this evaluation embed in the formal-bundle LMS.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith

variable {R : Arith} {v : R.Place} [v.Central] [SlopeTensor R]

namespace STFun.LocalTensor

open CategoryTheory.Langlands

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {F : STFun v.Tors C} (h : F.LocalTensor)
  (e : v.Eval) (k : ∀ X, len C (F X) = e.length X)

@[instance_reducible] def rows : RowFun R.B (FB C) :=
  v.formalRows.seq (h.sampleRows e.asLocal k)

theorem rows_toTFun : (h.rows e k).toTFun = v.formalT.seq h.fbT := rfl

variable [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}]

open FB

theorem exists_emb :
    ∃ i : e.system.Embedding ((system C).pull (h.rows e k)),
      ∀ {A : Row R.B} (x : v.Lat A.bdl),
        i (e.pt x) = ((h.rows e k).row A).point (h.bl (v.formalLat _ x)) := by
  let g := v.formalRaw.transPull (h.sampleHom e.asLocal k)
  have eq (A) (x y : v.raw A) :
      gap (e.hom x) (e.hom y) = gap (g x) (g y) := by
    change gap (e.pt x.val) (e.pt y.val) = gap
      (((h.rows e k).row A).point (h.bl (v.formalLat _ x.val)))
      (((h.rows e k).row A).point (h.bl (v.formalLat _ y.val)))
    rw [Row.gap_point, RowFun.row_dim]
    have he : gap (e.pt x.val) (e.pt y.val) =
        A.dim⁻¹ * e.length.bGap (v.formalLat _ x.val) (v.formalLat _ y.val) := by
      rw [e.bGap_formalLat, gap, ← e.pt_inf, e.rank_pt, e.rank_pt]
      ring
    rw [he]
    exact congrArg _ (h.gap_bl e.asLocal k _ _).symm
  obtain ⟨i, hi⟩ := LMS.Hom.exists_embedding_of_dense e.hom g e.denseRange_hom (eq _)
  exact ⟨i, fun x => hi ⟨x⟩⟩

def emb : e.system.Embedding ((system C).pull (h.rows e k)) :=
  (h.exists_emb e k).choose

theorem emb_pt {A : Row R.B} (x : v.Lat A.bdl) :
    h.emb e k (e.pt x) = ((h.rows e k).row A).point (h.bl (v.formalLat _ x)) :=
  (h.exists_emb e k).choose_spec x

end STFun.LocalTensor
end OAI.NumberTheory.Langlands
