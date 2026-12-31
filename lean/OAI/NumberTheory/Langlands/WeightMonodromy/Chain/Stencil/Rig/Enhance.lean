module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Stencil.Rig.Rules

/-!
# Enhancing slots; polynomial trade route

Work in a polynomial extension, with one field slot's readings
and a book of ordinary power coupons on a polynomial variable. We
can upgrade the difference. Upgrade both slots, then swap the slit
to the polynomial monomial and get the bonus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set Filter Topology Bose Tensor

set_option autoImplicit false

namespace Stencil.Rig

variable {J : Job} {P : Stencil J} (g : Rig P)

def balance (b s) := ∫ z, g.load s J.T z - g.hot s z ∂(beta b)

section

variable {K A L F : Type} [Field K] [CommRing A] [Algebra K A] [Finite F]
  (b : ℝ) (v : F → K)
  (φ : (L → K) →ₐ[K] A)

/-- End the slot with label taps as before, enhanced lenses on difference. -/
def plus (s) (r : L → F) (X : A) :=
  (g.plate (g.body s) r).map φ *
    (g.both s J.T).sheet b (φ (v ∘ r) - X)

lemma map_plus (ψ : A →ₐ[K] (L → K)) (e : ∀ x, ψ (φ x) = x) (s r)
    {X} (hX : ψ X = 0) :
    (g.plus b v φ s r X).map ψ = g.stop b v s J.T r := by
  rw [plus, Sheet.map_mul_hom,Sheet.map_map,
    show _ = id from funext e, Sheet.map_id, map_lens,map_sub,e,hX,sub_zero]
  rfl

variable {b v} {p : Price Space K} {τ : Tariff K}
  {w : Back Space K A} (H : ReadLaw p τ b w) (hv : ∀ t, τ.charge (v t) ≤ 0)
  [ChordAPI] {s : Spot}
include H hv

lemma plus_bill (hs : J.Fit s) (r X) (x) :
    bill p w (g.book b s X * g.plus b v φ s r X * x) ≤
      bill p w (g.book b s X * (g.warm b v s r).map φ * x) + g.balance b s := by
  have poly := H.mono (g.book_read H hs X) (g.pl_hot hs) (fun _ => min_le_right ..)
  have diff := H.add' ((g.mapped_warm H hv φ hs r).left _)
    ((H.neg poly).right _)
  rw [← sub_eq_add_neg] at diff
  have lens := narrow (g.both_upgrade hs (J.T_le.trans J.b_le)) (g.hot_base hs) (g.hot_le _)
  apply le_trans _ (H.upgrade_pay lens diff x)
  rw [plus, warm,Sheet.map_mul_hom,map_lens]
  simp only [← mul_assoc]
  exact (((H.upgrade_del (g.heater_upgrade hs) _).del_right _).mul_right _).mul_right _ |>.le

lemma plus_team (hs : J.Fit s) (r X) :
    g.Team p b w (g.book b s X * g.plus b v φ s r X) s (φ (v ∘ r)) X := by
  have base := g.mapped_plate H φ hv (g.body s) r
  have poly := g.book_read H hs X
  have load := H.mono poly (g.pl_load hs J.Hpos.le)
    (fun z => (g.load_le s z).trans (min_le_right ..))
  have diff := H.add' (base.left _)
    ((H.neg (H.mono load base.pl (g.both_upgrade hs J.Hpos.le).le)).right _)
  rw [← sub_eq_add_neg] at diff
  have read := H.upgrade_read (g.both_upgrade hs (J.T_le.trans J.b_le)) diff
  rw [mul_assoc] at read
  refine ⟨?_,poly.right _,read⟩
  have rd := H.mono read load.pl ((g.load_le s).trans (g.hot_le _))
  simpa using! H.add' rd (load.right _)

end

variable {K A F : Type} [Field K] [CommRing A] [Algebra K A] [Finite F]
  (b : ℝ) (v : F → K)
  (φ : (F × F → K) →ₐ[K] A)

def totalBalance := g.balance b J.left + g.balance b J.right

def targetShape (X Y) :=
  g.plus b v φ J.left Prod.fst X * g.plus b v φ J.right Prod.snd Y

lemma map_target (ψ : A →ₐ[K] (F × F → K)) (e : ∀ x, ψ (φ x) = x)
    {X Y} (hX : ψ X = 0) (hY : ψ Y = 0) :
    (g.targetShape b v φ X Y).map ψ = g.ports b v J.T Prod.fst Prod.snd := by
  rw [targetShape,Sheet.map_mul_hom,
    g.map_plus b v _ _ e _ _ hX,g.map_plus b v _ _ e _ _ hY]
  rfl

variable {b v} {p : Price Space K} {τ : Tariff K}
  {w : Back Space K A} (H : ReadLaw p τ b w) (hv : ∀ t, τ.charge (v t) ≤ 0)
  [ChordAPI]
include H hv

lemma route (X Y) {n : Lens Space} (hn : n.Upgrade g.common g.slit) :
    let coupons := g.book b J.left X * g.book b J.right Y
    bill p w (g.targetShape b v φ X Y * (coupons * g.prize b (X*Y^J.m))) ≤
      bill p w ((g.trial b v n).map φ * coupons) + ↑(g.totalBalance b + g.restore b) := by
  dsimp only
  rw [← mul_assoc,mul_comm (g.targetShape ..),targetShape,mul_mul_mul_comm]
  have left := g.plus_team φ H hv J.leaf_left.toFit Prod.fst X
  have right := g.plus_team φ H hv J.leaf_right.toFit Prod.snd Y
  apply (g.buy H (left.extend (dvd_mul_right ..)) (right.extend (dvd_mul_left ..)) hn).trans
  rw [EReal.coe_add,← add_assoc]
  apply add_le_add _ le_rfl
  rw [mul_assoc, mul_left_comm,totalBalance,EReal.coe_add,← add_assoc]
  apply (g.plus_bill φ H hv J.leaf_right.toFit _ _ _).trans
  rw [mul_left_comm]
  apply add_le_add _ le_rfl
  apply (g.plus_bill φ H hv J.leaf_left.toFit _ _ _).trans
  simp only [trial,payload,Sheet.map_mul_hom,map_lens,product,map_mul,map_pow]
  exact le_of_eq (congrArg (fun x => bill p w x + ↑(g.balance b J.left)) (by ac_rfl))

end Stencil.Rig
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
