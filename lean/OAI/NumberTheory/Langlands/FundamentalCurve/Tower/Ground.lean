module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
public import OAI.NumberTheory.Langlands.WireSys.Ground
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IntegralLabel

/-!
# Empty product and ground inclusion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

variable (T) [T.ProductLaws]

/-- For no axes, exactly the clear base cuts. -/
theorem empty_ground [IsEmpty J] :
    ∃ e : (T.prod J).Emb (ofCategory B.R.N), e.Surjective := by
  let f : J ↪ Unit := ⟨isEmptyElim,fun {j} => isEmptyElim j⟩
  let g : (T.prod Unit).Emb T.unary := (T.axis ()).inv (fun _ => T.axis_surjective ())
  let i := T.D.sub.incl.comp (g.comp (T.reindex f))
  have h : i.range ≤ B.R.nGenEmb.range := by
    rintro X _ ⟨p,rfl⟩
    apply (nGenEmb_range _).mpr
    change B.R.wireDeg (g _).val = 0
    rw [← T.d_axis (), show T.axis () (g _) = _ from Emb.app_inv .., T.d_eq_zero]
    exact T.reindex_mem_const_of_notMem f (by rintro ⟨j,-⟩; exact isEmptyElim j) p
  exact ⟨i.liftThrough _ h, Emb.onto_ground _⟩

theorem ground_range :
    ∃ e : (ofCategory B.R.N).Emb (T.prod J),
      ∀ {X} (p : (T.prod J).pred X), (∃ q, e q = p) ↔ ∀ j, (T.const j).mem p := by
  obtain ⟨g,hg⟩ := T.empty_ground (J := Empty)
  let f : Empty ↪ J := ⟨isEmptyElim,fun {j} => isEmptyElim j⟩
  refine ⟨(T.reindex f).comp (g.inv hg),fun p => ⟨?_,?_⟩⟩
  · rintro ⟨q,rfl⟩ j
    exact T.reindex_mem_const_of_notMem f (by rintro ⟨i,-⟩; exact isEmptyElim i) _
  · intro h
    obtain ⟨q,rfl⟩ := (T.reindex_iff f p).mpr fun j _ => h j
    exact ⟨g q, by rw [Emb.comp_app, Emb.inv_app]⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
