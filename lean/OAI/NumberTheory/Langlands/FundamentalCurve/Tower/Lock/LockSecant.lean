module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants
public import OAI.NumberTheory.Langlands.WireSys.UL.ULFull
public import OAI.NumberTheory.Langlands.WireSys.ULExist
public import OAI.NumberTheory.Langlands.WireSys.UL.ULHom

/-! Secants at a Lock. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
open scoped Ac
open WireSys RightAct

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] (L : T.Lock)
variable [RankQuotients.{0}] [T.SecantLaws]
variable {I J K : Type} [Finite J] [Finite K]
variable {U : UFrame I} {z : I → J → T.Z} {S : WireSys B.R.N}

lemma secant (h : T.Escapes z U.f)
    (Q : UL U (fun _ => L.unary) S) :
    ∃! e : (L.prod J).Emb S, ∀ (j : J) {X} (x : L.unary.pred X),
      e (L.axis j x) = Q.cls fun i => L.shift (z i j) x := by
  let := L.unary_attained
  let := Q.attained
  apply L.product.extend (g := fun j => Q.lift fun i => L.shift (z i j))
  obtain ⟨S',⟨Q'⟩⟩ := (bdd_const U T.unary).exists_ul
  obtain ⟨e,he,_⟩ := h.secant Q'
  apply (ProductLaw.comp_iff (Q.mapEmb Q' fun _ => L.unarySub.incl)).mp
  convert L.product.law.comp (e.comp (L.prodSub J).incl) using 1
  funext j
  apply Emb.ext
  intro X x
  rw [Emb.comp_app, Q.lift_app, Q.mapEmb_cls]
  exact (he j (L.unarySub.incl x)).symm

lemma multiSecant {f : J → K} (h : T.EscapesOn f z U.f)
    (Q : UL U (fun _ => L.prod K) S) :
    ∃! e : (L.prod J).Emb S, ∀ (j : J) {X} (x : L.unary.pred X),
      e (L.axis j x) = Q.cls fun i => L.axis (f j) (L.shift (z i j) x) := by
  let := Q.attained
  apply L.product.extend (g := fun j => Q.lift fun i => (L.axis (f j)).comp (L.shift (z i j)))
  obtain ⟨S',⟨Q'⟩⟩ := (bdd_const U (T.prod K)).exists_ul
  obtain ⟨e,he,_⟩ := h.secant Q'
  apply (ProductLaw.comp_iff (Q.mapEmb Q' fun _ => (L.prodSub K).incl)).mp
  convert L.product.law.comp (e.comp (L.prodSub J).incl) using 1
  funext j
  apply Emb.ext
  intro X x
  rw [Emb.comp_app, Q.lift_app, Q.mapEmb_cls]
  exact (he j (L.unarySub.incl x)).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock

