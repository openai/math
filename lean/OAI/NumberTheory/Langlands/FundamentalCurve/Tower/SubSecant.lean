module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants
public import OAI.NumberTheory.Langlands.WireSys.RightAct.Family.Sub
public import OAI.NumberTheory.Langlands.WireSys.GenerateAttain
public import OAI.NumberTheory.Langlands.WireSys.UL.ULFull
public import OAI.NumberTheory.Langlands.WireSys.ULExist
public import OAI.NumberTheory.Langlands.WireSys.UL.ULHom

/-!
# Limiting embeddings for subproducts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Filter Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {I J K : Type} [Finite J] {X : B.R.N}

/-- Product subsystem given one unary subsystem (same for all axes). -/
abbrev subpower (V : T.unary.Sub) (J : Type) [Finite J] :=
  T.product.sub (fun _ : J => V)

def subaxis (V : T.unary.Sub) (j : J) :
    V.sys.Emb (subpower V J).sys :=
  (subpower V J).lift ((T.axis j).comp V.incl)
    (fun p => T.product.axis_mem_sub _ _ (V.incl_mem p))

theorem generate_subaxis (V : T.unary.Sub) :
    (⨆ j : J, (subaxis V j).range).attain = ⊤ := by
  let e := fun j : J => (T.axis j).comp V.incl
  have he (j) : (e j).range = (T.axis j).image V := by
    simp only [e, Emb.range_comp, Emb.range_incl]
  have le (j) : (e j).range ≤ subpower V J := by
    rw [he]; exact T.product.image_le_sub (fun _ : J => V) j
  exact Emb.into_generated _ le (by simp only [he]; exact le_rfl)

variable {V : T.unary.Sub} {z : I → J → T.Z} {U : UFrame I}
  {S : WireSys B.R.N}

theorem Escapes.subSecant [RankQuotients.{0}] [T.SecantLaws] [V.sys.Attained]
    (h : T.Escapes z U.f) (hv : T.D.action.Stable V) (Q : UL U (fun _ => V.sys) S) :
    ∃! e : (subpower V J).sys.Emb S,
      ∀ (j : J) {X} (p : V.sys.pred X),
        e (subaxis V j p) = Q.cls fun i => (T.D.action.restrict hv).act (z i j) p := by
  let g (j : J) : V.sys.Emb S :=
    Q.lift fun i => (T.D.action.restrict hv).act (z i j)
  obtain ⟨R, P⟩ := exists_ul U (fun _ => T.unary) (bdd_const _ _)
  obtain ⟨P⟩ := P
  obtain ⟨e, he, -⟩ := h.secant P
  let m := Q.mapEmb P (fun _ => V.incl)
  have haxis {X} (j : J) (p : V.sys.pred X) :
      m (g j p) = e (T.axis j (V.incl p)) := by
    simp only [m, g, UL.lift_app, UL.mapEmb_cls, he j]
    rfl
  have : S.Attained := Q.attained
  have le : subpower V J ≤ e.comap m.range := by
    refine T.product.sub_le (e.attainClosed_comap m.attainClosed_range) ?_
    intro j
    refine Emb.image_le_iff.mpr ?_
    exact fun _ x hx => ⟨_, haxis j ⟨x, hx⟩⟩
  let f := (e.comp (subpower V J).incl).liftThrough m
    (Emb.range_le_iff.mpr fun p => le ((subpower V J).incl_mem p))
  have hf (j) {X} (p : V.sys.pred X) : f (subaxis V j p) = g j p := by
    apply m.injective
    simp only [f, Emb.app_liftThrough, haxis]; rfl
  refine ⟨f, hf, fun f' hf' => ?_⟩
  exact Emb.ext_of_generate (generate_subaxis V)
    (fun j => Emb.ext (fun p => (hf' j p).trans (hf j p).symm))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
