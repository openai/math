module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Large.Net
public import OAI.NumberTheory.Langlands.FundamentalCurve.Large.Classifies
import OAI.NumberTheory.Langlands.FundamentalCurve.Large.BigTorsor.Reduce
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoeffClassification

/-!
# Large-coefficient universality reduces to small-coefficient universality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Large

open Sites CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}
variable {K : Type} [Group K] [TopologicalSpace K]
variable {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {T : TransLaw D K} {φ ψ : K →ₜ* G}

open Extension

-- Full faithfulness in coordinates. Again we fit all values in a small
-- subgroup, here by using just the anchor and not the edges.
private theorem intertwiner [MetrizableSpace G] (net : HasNet D) (u : Universal T)
    (a : (X : D.Test) → C(X.base.space, G))
    (nat : ∀ {X Y : D.Test} (f : X ⟶ Y) (x), a X x * φ (T.trans f x) =
      ψ (T.trans f x) * a Y (locMap f x)) :
    ∃ c : G, (∀ g, c * φ g = ψ g * c) ∧ (∀ X x, a X x = c) := by
  obtain ⟨w⟩ := net
  obtain ⟨B, h⟩ := Piece.exists_containing
    (Sum.elim (a w.C) (Sum.elim φ ψ))
  have hφ g : φ g ∈ B.subgroup := h (.inr (.inl g))
  have hψ g : ψ g ∈ B.subgroup := h (.inr (.inr g))
  have ha X x : a X x ∈ B.subgroup := by
    rw [← mul_inv_cancel_right (a X x) (φ (T.trans (w.r X) x)), nat]
    exact B.subgroup.mul_mem (B.subgroup.mul_mem (hψ _) (h (.inl _)))
      (B.subgroup.inv_mem (hφ _))

  obtain ⟨p, hp⟩ := B.liftHom φ hφ
  obtain ⟨q, hq⟩ := B.liftHom ψ hψ
  choose b hb using fun X => B.lift _ (ha X)
  let m : (T.push p).Hom (T.push q) := {
    val := b
    natural f x := B.inj (by simp [hb, hp, hq, nat]) }
  obtain ⟨c, ⟨hc, hv⟩, -⟩ := u.conjugator m
  refine ⟨B.inc c, fun g => ?_, ?_⟩
  · simpa [hp, hq] using congrArg B.inc (hc g)
  · exact fun X x => (hb X x).symm.trans (congrArg B.inc (hv X x))

variable [IsSite D] [MetrizableSpace G]

set_option backward.isDefEq.respectTransparency.types false in
private theorem ff (net : HasNet D) (u : Universal T) (φ ψ : K →ₜ* G) :
    Function.Bijective (arrow T φ ψ) := by
  constructor
  · intro c d e
    obtain ⟨X, ⟨x⟩⟩ := u.hasTest
    let ev (m : (extension T φ).Hom (extension T ψ)) : C(X.base.space, G) :=
      m.app (1 : C(X.base.space, G))
    exact Subtype.ext (mul_right_cancel (DFunLike.congr_fun (congrArg ev e) x))
  · intro m
    let b (X : D.Test) : C(X.base.space, G) → C(X.base.space, G) := m.app
    have hb X g : b X g = b X 1 * g := by
      calc
        _ = b X (1 * g) := by rw [one_mul]
        _ = _ := m.eqvt _ _
    have nat {X Y} (f : X ⟶ Y) (x) :
        b X 1 x * φ (T.trans f x) = ψ (T.trans f x) * b Y 1 (locMap f x) := by
      have e := m.natural f (1 : C(Y.base.space, G))
      change b X (tr T φ f * 1) = tr T ψ f * (b Y 1).comp (locMap f) at e
      rw [mul_one, hb] at e
      exact DFunLike.congr_fun e x
    obtain ⟨c, hc, hv⟩ := intertwiner net u (fun X => b X 1) nat
    refine ⟨⟨c, hc⟩, BigTorsor.Hom.ext ?_⟩
    funext X g
    change C(X.base.space, G) at g
    have h : b X 1 = ContinuousMap.const _ c := ContinuousMap.ext (hv X)
    exact ((hb X g).trans (congrArg (· * g) h)).symm

/-- Universality for large coefficients, given universality for small ones.
The domain K is still small; the target group G can now be any metrizable
topological group of the full topos universe. -/
theorem classifies (net : HasNet D) (u : Universal T) : Classifies T G := by
  refine ⟨?_, ff net u⟩
  intro P
  obtain ⟨r⟩ := P.reduce net
  obtain ⟨φ, ⟨q⟩⟩ := u.versal r.Q
  let ρ := r.B.inc.comp φ
  let p X := r.embed (q.val X)
  have hp {X Y} (f : X ⟶ Y) :
      P.res f (p Y) = P.act (p X) (tr T ρ f) := by
    unfold p; rw [r.natural, q.natural, r.act]; rfl
  let iso : (extension T ρ).Hom P := {
    app {X} := P.act (p X)
    natural f g := by
      erw [P.res_act, hp, ← P.act_mul]
      rfl
    eqvt _ _ := P.act_mul .. }
  exact ⟨ρ, iso, fun X => P.regular (p X)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Large
