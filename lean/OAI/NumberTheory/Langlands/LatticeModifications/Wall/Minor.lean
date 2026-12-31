module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG.BGArrow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop.Cash
import OAI.NumberTheory.Langlands.ZeroCycle

/-!
# Backdrop seam order as low-line character
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open CategoryTheory AG Shape

private lemma map_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {n : ℕ} {E : Type} (x : Gauge n E A) (f : A →+* B) (g : B →+* C) :
    Gauge.map g (Gauge.map f x) = Gauge.map (g.comp f) x := rfl

private lemma Ground.res₁_lower_for_cash {G : Ground} (A : G.Alg) :
    (G.res₁ A).comp (JetRing.lower (show (1 : ℕ∞) ≤ ⊤ from le_top)) =
      WittVector.constantCoeff.comp (G.unjet A) := by
  apply RingHom.ext
  intro z
  obtain ⟨z,rfl⟩ := JetRing.of_surjective z
  simp [res₁, unjet_of, JetRing.residue_of]

namespace BG

open AlgebraicGeometry.Langlands

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Special O}
  {D : CFF.FunctionField R.k} {T : Finset D.Places} (b : BG X D T)

lemma backdrop_gen : b.backdrop.generic = b.gen.score :=
  (b.main.score_map (D.regGen T)).symm

lemma backdrop_sat (w : D.Places) :
    b.backdrop.satGen w = ((b.sat w).map (D.locGen w)).score :=
  ((b.sat w).score_map (D.locGen w)).symm

lemma adapter (i : S.Panel) (w : D.Places) :
    b.backdrop.adapter i w =
      Gauge.map (R.unjet D.Gen) ((S.dstLead i.1 i.2).act (b.seam w)) := by
  have h := b.backdrop.adapter_spec i w
  rw [b.backdrop_gen, b.backdrop_sat, ← b.compat, ← BG.gen] at h
  let u := S.rationalClutch.changeActor (b.fits w) i.1
  have e : (b.gen.act (b.seam w) (b.fits w)).score i.1 = (b.gen.score i.1).act u :=
    b.gen.badge.score_act ..
  rw [e] at h
  exact Gauge.laurent_injective
    (mul_left_cancel (h.trans (Tags.Framed.post_act u _ _).symm))

lemma order_det (i : S.Panel) (w : D.Places) (g : (S.gd 1).arr D.Gen)
    (h : g.actor = Actor.lower le_top (b.seam w)) :
    b.backdrop.order i w =
      D.ord w (((S.pane i.1 i.2 (((S.profile i.1).step i.2).factor)).low.mat g).det) := by
  let j := (S.profile i.1).step i.2
  let v := S.dstLead i.1 i.2
  rw [Backdrop.order, b.adapter, Step.map_lowMinor, GD.Pane.low_mat_dst]
  change _ = D.ord w (j.lowMinor (Gauge.map (R.res₁ D.Gen) (v.act g.actor)))
  rw [h, ← v.lower]
  rw [map_comp, map_comp, Ground.res₁_lower_for_cash]


/-- Degree for the price of horizontal challengers is exactly the
sum of the leg-angle contributions. This needs the low line, not
the high one: voltage is a low-minor valuation. It is the negative
of the high line in real Picard by Frobenius cycle. -/
theorem cash_of_degree (h : (1 : ℕ∞) ≤ O.level)
    (d : EPicR X.gd →ₗ[ℝ] ℝ)
    (hd : ∀ c : X.gd.Char, d (EPicR.cls c.line) =
      ∑ w ∈ T, (D.ord w (c.fn (b.arrow w)) : ℝ)) (v : S.Panel → ℝ) :
    d (X.hrz (-S.signed v)) = b.backdrop.cash v := by
  rw [X.hrz_eq h, S.widthPrice_signed_formula, map_neg, S.signed_signed,
    map_sum, map_sum, Backdrop.cash_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  let e := ((S.profile i.1).step i.2).factor
  let c := (S.pane i.1 i.2 e).low.det
  have cls : -EPicR.cls (S.panelLine i) = EPicR.cls c.line :=
    (S.pane_low_clsR i.1 i.2 e).symm
  rw [Pi.neg_apply, neg_smul, ← smul_neg, cls, map_smul, EPicR.pull_cls, map_smul,
    ← GD.Char.pull_line, hd, smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
  rw [b.order_det i w ((X.lowMap h).arr.app (b.arrow w))]
  · rfl
  · exact Actor.lower_lower _ _ _

end BG
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
