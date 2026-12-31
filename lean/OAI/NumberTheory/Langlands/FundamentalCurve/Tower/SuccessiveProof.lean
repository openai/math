module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Successive
public import OAI.NumberTheory.Langlands.WireSys.ULExist

/-!
# Detaching one more axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections


open WireSys Filter Topology

variable {B : Base} [B.R.NeutralTensor] {I J : Type} [Finite J] (T : Tower B)
  {X : B.R.N}

namespace Slides

open Classical in
private def seat (s : Set J) (z : J → T.Z) (j : J) : T.unary.Emb (T.prod (Option J)) :=
  if j ∈ s then T.axis (some j)
  else (T.axis none).comp (T.D.action.act (z j))

set_option backward.isDefEq.respectTransparency.types false in
private theorem finalRank [T.product.Valid] (t : T.unary.Recipe J X)
    (s : Set J) (z : J → T.Z) (hs : sᶜ.Subsingleton) :
    rk (t.eval (seat T s z)) = rk (t.eval T.axis) := by
  classical
  let e : J ↪ Option J := ⟨fun j => if j ∈ s then some j else none, by
    intro j k h
    dsimp only at h
    split_ifs at h with a b b <;> simp_all
    exact hs a b⟩
  let a : J → T.Z := fun j => if j ∈ s then 1 else z j
  let g := (T.reindex e).comp (T.act a)
  rw [← g.rk_app (t.eval T.axis), t.emb (w := seat T s z)]
  intro j Y p
  have ac : T.act a (T.axis j p) = T.axis j (T.D.action.act (a j) p) := T.product.act_axis ..
  rw [show g _ = _ from Emb.comp_app .., ac, reindex_axis]
  by_cases h : j ∈ s
  · simp [e, a, h, seat]
  · simp [e, a, h, seat]

private theorem slide [RankQuotients.{0}] [T.SecantLaws] [DecidableEq J]
    (t : T.unary.Recipe J X) (s : Set J) (j : J) (hj : j ∉ s) (z : J → T.Z) :
    Tendsto (fun u => rk (t.eval (seat T s (Function.update z j u))))
      (comap (fun w : T.Z => w.1.toAdd) atBot)
      (𝓝 (rk (t.eval (seat T (insert j s) z)))) := by
  rw [tendsto_iff_ultrafilter]
  intro V hV
  let U : UFrame T.Z := ⟨V⟩
  let f (i : Option J) := if i = some j then none else i
  let v (u : T.Z) (i : Option J) := if i = some j then u else 1
  have esc : T.EscapesOn f v U.f := by
    have h : Tendsto (fun w : T.Z => w.1.toAdd) U.f atBot := tendsto_iff_comap.mpr hV
    have abs : Tendsto (fun w : T.Z => |w.1.toAdd|) U.f atTop :=
      tendsto_atTop_mono (f := fun w => -w.1.toAdd) (fun _ => neg_le_abs _)
        (tendsto_neg_atBot_atTop.comp (f := fun w : T.Z => w.1.toAdd) h)
    intro i k he ne
    unfold f at he
    split_ifs at he with a b b
    · exact False.elim (ne (a.trans b.symm))
    · simpa [v,a,b]
    · simpa [v,a,b]
    · contradiction
  obtain ⟨S,⟨Q⟩⟩ := (bdd_const U (T.prod (Option J))).exists_ul
  obtain ⟨g,hg,-⟩ := esc.secant Q
  rw [← g.rk_app (t.eval _), t.emb_ul Q _ (fun u => seat T s (Function.update z j u)) g]
  · exact Q.tendsto_rk _
  intro i Y p
  by_cases h : i = j
  · subst i
    simpa [f,v,seat,hj] using hg (some j) p
  by_cases hi : i ∈ s
  · simpa [f,v,h,seat,hi] using hg (some i) p
  · simpa [f,v,seat,h,hi] using hg none (T.D.action.act (z i) p)

end Slides

open Slides in
theorem successive [RankQuotients.{0}] [T.product.Valid] [T.SecantLaws] :
    T.Successive J := by
  intro X t
  refine ⟨(fun s z => rk (t.eval (seat T s z))), ?_, fun s => slide T t s, finalRank T t⟩
  intro z
  rw [← (T.axis (none : Option J)).rk_app (t.eval (fun j => T.D.action.act (z j))),
    t.emb (w := seat T ∅ z)]
  intro j Y p
  simp [seat]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
