module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PureScalar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Subst
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryIdeal
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns

/-! # Scalars among row-invariants -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

variable {k W M : Type} [Field k] {P : Pool W} {m : M → Model k P}
variable {G : Ground} {A : Arena G}
variable {B : Stage m} {i : M} {s : Scores A (m i).R}

theorem eq_scalar_read (h : Scores.PureScalar (m i) s) (x : B.Chart)
    (hx : ∀ p, B.rowMap p x = x) (hr : s.rat (B.read i x)) :
    ∃ c : k, B.read i x = algebraMap k _ c := by
  obtain ⟨I,hi⟩ := (m i).cover (B.read i x)
  obtain ⟨p,hp⟩ := B.row_avoiding _ (Pool.finite_small I)
  refine h _ hr I (I.map p.emb) hi ?_ ?_
  · rw [← hx p, B.read_rowMap]
    exact (m i).move_mem (B.rowMove p) hi
  · rw [Finset.disjoint_left]
    rintro j hj hj'
    obtain ⟨a,-,rfl⟩ := Finset.mem_map.mp hj'
    exact hp a hj

theorem Localizes.eq_scalar_chart (l : B.Localizes i s) (h : Scores.PureScalar (m i) s)
    (x : B.Chart) (hx : ∀ p, B.rowMap p x = x) :
    ∃ c : k, x = algebraMap k _ c := by
  obtain ⟨c,hc⟩ := eq_scalar_read h x hx (l.strict x).rat
  refine ⟨c, l.injective ?_⟩
  rw [AlgHom.commutes, hc]
