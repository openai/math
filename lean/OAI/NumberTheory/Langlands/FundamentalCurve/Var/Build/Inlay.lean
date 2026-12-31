module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Segment
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Badge
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.TensorPP.InsertPP

/-!
# Placing coin copies
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build

open CategoryTheory.Langlands
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable [Ready t] {ι κ ν τ : Type}
variable {I : Type} [Serre.Available.{0}] {U : UFrame I}
variable {W X Y Z : World R U}
variable {d : I → Deck t}


section
variable {N : Ac.{0}} [Abel N] [Tensor N] [TensorExact N]
  {α : Type} {a b c : Ctx α}

omit [Serre.Available] in
/-- Place via a given split into placed context and complementary c. -/
lemma placed (l : a.Emb b) (f : (a.pair c).Iso b)
    (h : ∀ j, f (.inl j) = l j) (L : α → N) (S : Sb (a.eval L)) :
    Badge.place l L S = (f.coh L).hom.push (S.tensor ⊤) := by
  rw [Sb.tensor_top]
  exact (TensorPP.ofCategory N).insert_eq (e := l) ⟨_,f,h⟩ L S

end

namespace Board

variable (p : Board d ι X) (q : Board d κ Y) (w : Shape)

lemma place_one (j : w.pos) (r) :
    Badge.place ((Emb.refl (.leaf X)).pair (Emb.leaf (cells Y w) j)) id ((p.pair q).eval r) =
      (p.pair (q.copies w)).eval (r.relabel (Sum.map id (Prod.mk j))) := by
  obtain ⟨s,f,e,m,h,a,_⟩ := q.segment w j
  rw [placed _ ((Iso.assoc ..).trans ((Iso.refl _).pair f)),
    Iso.coh_trans,Iso.coh_assoc,Iso.coh_pair,Iso.coh_refl]
  · erw [tensor_left (p.pair q) (q.copies s)]
    refine (((Move.assoc ..).trans ((Move.refl p).pair m)).eval _).trans ?_
    rw [Rule.relabel_relabel]
    refine congrArg (fun t ↦ (p.pair (q.copies w)).eval (r.relabel t)) (funext ?_)
    rintro (_ | b)
    · rfl
    · exact congrArg Sum.inr (a b)
  · rintro (_ | _)
    · rfl
    · exact congrArg Sum.inr h

lemma place_pair {j k : w.pos} (n : j ≠ k) (r) :
    Badge.place
      (((Emb.leaf (cells Y w) j).join (Emb.leaf (cells Y w) k) (fun _ _ ↦ n)).trans
        (.inr (.leaf X) _)) id ((q.pair q).eval r) =
      (p.pair (q.copies w)).eval
        (r.relabel (Sum.inr ∘ Sum.elim (Prod.mk j) (Prod.mk k))) := by
  obtain ⟨s,f,e,m,h,g,a,b⟩ := q.segment_pair w n
  rw [placed _ ((Iso.assoc ..).symm.trans ((f.pair (.refl _)).trans (.braid ..))),
    Iso.coh_trans,Iso.coh_symm,Iso.coh_assoc,Iso.coh_trans,Iso.coh_pair,Iso.coh_refl,Iso.coh_braid]
  · erw [tensor_left (q.pair q) ((q.copies s).pair p)]
    refine (((Move.assoc ..).symm.trans ((m.pair (.refl p)).trans (.braid ..))).eval _).trans ?_
    rw [Rule.relabel_relabel]
    refine congrArg (fun t ↦ (p.pair (q.copies w)).eval (r.relabel t)) (funext ?_)
    rintro (i|i)
    · exact congrArg Sum.inr (a i)
    · exact congrArg Sum.inr (b i)
  · rintro (_ | _)
    · exact congrArg Sum.inr h
    · exact congrArg Sum.inr g

end Board
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
