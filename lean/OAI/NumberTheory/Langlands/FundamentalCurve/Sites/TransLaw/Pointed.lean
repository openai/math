module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Unique
public import OAI.NumberTheory.Langlands.FundamentalCurve.Inertia

/-!
# Pushout corepresentation on pointed classes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open _root_.CategoryTheory Opposite TopologicalSpace

namespace TransLaw

variable {k : Type} [CommRing k] {D : Display k} [IsSite D]
  {G H : Type} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (S : TransLaw D G) {φ ψ : G →ₜ* H}
  {X : D.Test}

/-- Pushout point for given lift `t` of a test. Coordinate `t` in [G],
thus the geometric fiber (space singleton). -/
def point (φ : G →ₜ* H) (t : G) : (S.standard φ).obj X :=
  ⟨.const _ (φ t)⟩

variable [MetrizableSpace H]

/-- Every pointed torsor on a geometric test obtained this way. -/
theorem pointed_surj (h : Universal S)
    (geo : Geometric X.base) (t : G) (P : Torsor D H) (p : P.obj X) :
    ∃ (φ : G →ₜ* H) (a : (S.standard φ).Hom P) (b : P.Hom (S.standard φ)),
      (∀ {Y} (v : (S.standard φ).obj Y), b.app (a.app v) = v) ∧
      (∀ {Y} (v : P.obj Y), a.app (b.app v) = v) ∧
      a.app (S.point φ t) = p := by
  let := geo.field.toField
  let x : X.base.space := ⟨⊥,Ideal.isPrime_bot⟩
  obtain ⟨φ,⟨q⟩⟩ := h.versal P
  let c := (φ t)⁻¹ * P.coord (q.val X) p x
  let ψ : G →ₜ* H := {
    toFun := fun g => c⁻¹ * φ g * c
    map_one' := by simp
    map_mul' := by intros; simp [mul_assoc]
    continuous_toFun := (continuous_const.mul φ.continuous).mul continuous_const }
  have e g : c * ψ g = φ g * c := by
    change c * (c⁻¹ * _ * _) = _
    simp [mul_assoc]
  let f := (S.push ψ).frame
  let r := q.pre (homConst S c e)
  refine ⟨ψ,f.send r,r.send f,fun _ => Torsor.Frame.send_send ..,
    fun _ => Torsor.Frame.send_send ..,?_⟩
  have ep : S.point ψ t = (S.standard ψ).act (f.val X) (.const _ (ψ t)) :=
    ULift.ext _ _ (one_mul _).symm
  rw [ep,Torsor.Hom.eqvt,Torsor.Frame.send_val]
  change P.act (P.act (q.val X) (.const _ c)) _ = p
  rw [← P.act_mul,P.act_eq_iff]
  ext y
  rw [Subsingleton.elim y x]
  change c * ψ t = _
  rw [e]
  exact mul_inv_cancel_left ..

/-- Full faithfulness (discrete source groupoid): only the identity is pointed.
On the RHS coordinates in [H], so well typed. -/
theorem pointed_unique (h : Universal S) (geo : Geometric X.base) (t : G)
    (a : (S.standard φ).Hom (S.standard ψ))
    (hp : a.app (S.point φ t) = S.point (X := X) ψ t) :
    φ = ψ ∧ ∀ {Y} (v : (S.standard φ).obj Y), (a.app v).down = v.down := by
  let := geo.field.toField
  let x : X.base.space := ⟨⊥,Ideal.isPrime_bot⟩
  obtain ⟨c, ⟨hc,rfl⟩,_⟩ := S.arrows h a
  have : c = 1 := by
    apply mul_left_cancel (a := ψ t)
    rw [mul_one,← hc]
    exact congrArg (fun p => p.down x) hp
  subst c
  exact ⟨by ext g; simpa using hc g, fun _ => ContinuousMap.ext fun _ => one_mul _⟩

end TransLaw
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
