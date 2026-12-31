module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Spire
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Collect: exit temporary pins at critical residual
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Rule
namespace Arc
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d : Machine D.P} {E F G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {c p : Loom D.P m.A} {w u : c.pos → Portion M}

variable (D) in
/-- Project after adding pins, using windows, to an amplifier. -/
def collect (c : Loom D.P m.A) (u) (T : Rule m E) :=
  Rule.push ((tBraid ..).hom ≫ₐ E ◁ₐ (D.L.batch c u).map)
    (Rule.curry c (T.fat c))

lemma formula_collect (ht : D.Formula T) (c : Loom D.P m.A) (u) :
    D.Formula (D.collect c u T) :=
  Template.push (Template.curry D.scene (Template.extend ht _)) _

lemma collect_mono (h : T ≤ U) (c : Loom D.P m.A) (u) :
    D.collect c u T ≤ D.collect c u U := fun _ _ =>
  Mor.push_mono _ (Mor.push_mono _ (h ..))

lemma collect_apply (i : m.Emb n) :
    D.collect c u T n i =
      (tAssoc ..).hom.push ((pay n (shiftL i.a c) (D.L.batch c u).map E).push
        (T _ (i.trans (.take _ _)))) := by
  rw [collect,push,curry,← Mor.seq_push,← Mor.seq_push]
  exact congrArg (fun f => Mor.push f (T _ (i.trans (.take _ _)))) (by
    unfold hatch pay leanRight
    strings!)

lemma collect_le (ht : D.Formula T) (c : Loom D.P m.A) (u) :
    D.collect c u T ≤ T.amplify ⊤ := by
  intro n i
  rw [collect_apply]
  exact Mor.push_mono _ ((Template.structural D.scene D.badge ht).pay_le ..)

lemma Cross.collect_mass [SurfaceTheorem] {Y} (h : D.Cross m c X Y)
    {r} (hr : Ripe M r) (e : M.resp X (D.L.queries c) = M.tile _ r)
    (ht : D.Formula T) :
    D.mass (D.collect c (fun _ => .inl r) T) X = D.mass (T.fat c) Y * D.L.fare c X := by
  obtain ⟨n,i,hi⟩ := h.legal.exists_at
  have g := D.jewel.critical hi.green (c := shiftL i.a c) h.sp hr
    (by rw [D.resp_shift,hi.cov,e])
  apply mul_left_cancel₀ hi.pos.ne'
  rw [← hi.measure h.legal (formula_collect ht ..), mul_comm (D.mass (T.fat c) Y), ← mul_assoc,
    ← (show _ = D.S.total n * D.L.fare c X from (D.total_take c i hi.green).trans (by rw [hi.cov])),
    ← (h.add hi).measure h.post (Template.extend ht _), collect_apply,rk_iso]
  refine le_antisymm ?_ ?_
  · conv_rhs =>
      rw [rk_drop (pay n (shiftL i.a c) (D.L.batch c (fun _ => .inl r)).map E)]
    apply le_add_of_nonneg_right
    exact le_trans (by rw [Sb.rk_bot]) (rk_mono bot_le)
  · have j := D.L.pay_bound (shiftL i.a c) (fun _ => .inl r)
      (ht.le _ (i.trans (.take _ (shiftL i.a c))))
    rw [g.1, zero_mul,add_zero] at j
    exact j

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
