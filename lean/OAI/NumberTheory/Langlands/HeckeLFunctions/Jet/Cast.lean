module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Glint
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Range
import OAI.NumberTheory.Langlands.WireSys.GenerateAttain
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint.PaintCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic

/-!
# A cast of stands, one on each axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ED ArithmeticIntersections Arith Scope FundamentalCurve Tower
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {n : ℕ} (M : Mosaic T n)

open WireSys

variable {M} {i j : Fin n}

abbrev slit (T : Tower B) : T.unary.Emb (booth (apex T)).sys :=
  ((apex T).horiz false).emb

lemma slit_full [ResolutionAPI false] (T : Tower B) : (slit T).Surjective :=
  ((apex T).D.sub.horiz_valid false (by simp)).full

namespace Stand

lemma match_beam (a : Stand M i) : a.P.Match (M.beam i) := by
  intro _ _ f
  rw [Paint.cost, a.hue]

variable [T.ProductLaws]

lemma span (f : (i : Fin n) → Stand M i) :
    (⨆ i, (f i).x.j.e.range).attain = ⊤ := by
  have h i : M.incl.comp (T.axis i) = (f i).x.j.e.comp (slit T) := by
    ext _ p
    apply (M.out.injective _)
    exact (M.round _).trans ((f i).pose p).symm
  have : M.incl.Surjective := fun _ p => ⟨_, M.back p⟩
  apply top_unique
  rw [← Emb.surjective_iff.mp this, Emb.range_of_generate (T.product.generated _) h]
  apply Sub.attain_mono
  refine iSup_mono (fun i _ _ ⟨p,e⟩ => ⟨_, e⟩)

variable [ResolutionAPI false] (a : Stand M i) (b : Stand M j)

lemma calm (e : i ≠ j) : Calm b.P a.x.j := by
  intro X p
  obtain ⟨q,rfl⟩ := slit_full T p
  change b.P.hue _ = 0
  rw [b.hue]
  exact (ProductLaws.d_eq_zero ..).mpr ((a.pose q).symm ▸ T.axis_const e.symm q)

lemma range (f : (i : Fin n) → Stand M i) (e : i ≠ j) :
    Orbit.Range (f i).x (f j).x where
  west := calm _ _ e
  east := calm _ _ e.symm
  span := by
    refine ⟨_, _, span f, fun z => ?_⟩
    by_cases h : z = i
    · exact .inl (by rw [h])
    by_cases k : z = j
    · exact .inr (.inl (by rw [k]))
    exact .inr (.inr ⟨calm _ _ h, calm _ _ k⟩)

lemma integral (e : i ≠ j) {X Y} (t : (booth (apex T)).A X Y) :
    (b.P.bundle X).Integral (b.P.bundle Y) (b.P.arr (a.x.j.arr t)) := by
  have h : b.P.hue (a.x.j.cut ((booth (apex T)).graph t)) = 0 :=
    calm a b e _
  rw [← Bundle.integral_form, ← Form.pole_eq_zero, b.gray.pole,
    Paint.cost, ← a.x.j.graph, h]
  simp

lemma side [Division] [Algebra K0 B.k] (e : i ≠ j) :
    Side (enamel B) a.x b.x := by
  intro _ s _
  exact ⟨fun c => integral a b e (s.q.op c), fun c => integral b a e.symm (s.q.op c)⟩

end Stand

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
