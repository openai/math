module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.TollAPI
public import OAI.NumberTheory.Langlands.EN.EmitterCore
public import OAI.NumberTheory.Langlands.Digit.API
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Double
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Reel
import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.Earnings
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid.ScreenBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.TicksLayer
import OAI.NumberTheory.Langlands.EN.ReadLine
import OAI.NumberTheory.Langlands.EN.Solar

/-!
# Graph-winding charge via doubling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Arith Meters Price EN Passive Real _root_.MeasureTheory

private lemma graph_turn (G : Geo finiteKit)
    (D E : ALab finiteKit) (A : D →+ E) {s : ℝ} (hs : 0 ≤ s) :
    push (overturn D E) (readLine G (graph D E A) s ⊗ₑ anchor G D.lab s) =
      readLine G (graph D E A) s ⊗ₑ anchor G D.lab s := by
  rw [← readLine_all, ← readLine_prod]
  refine push_readLine _ _ _ _ ?_ hs
  rintro ⟨⟨x,y⟩,d⟩ ⟨⟨u,v⟩,b⟩
  rw [overturn_apply,overturn_apply]
  change ((y : E) + A x, (d : D)) = ((v : E) + A u, (b : D)) ↔
    (-(y : E) + A ((d : D)-x),d) = (-(v : E) + A ((b : D)-u),b)
  rw [map_sub,map_sub,Prod.mk.injEq,Prod.mk.injEq,and_congr_left_iff]
  rintro rfl
  rw [show -y + (A d - A x) = A d - (y + A x) by abel,
    show -v + (A d - A u) = A d - (v + A u) by abel]
  simp

private lemma anchor_turn (G : Geo finiteKit)
    (D E : ALab finiteKit) {s : ℝ} (hs : 0 ≤ s) :
    push (overturn D E) (0 ⊗ₑ anchor G D.lab s) =
      0 ⊗ₑ anchor G D.lab s := by
  rw [← readLine_snd]
  refine push_readLine _ _ _ _ ?_ hs
  rintro ⟨⟨x,y⟩,d⟩ ⟨⟨u,v⟩,b⟩
  rw [overturn_apply,overturn_apply]
  rfl

private lemma under_of {f : ℝ → ℝ} {m : ℝ}
    (h : ∀ a b : ℝ, a ≤ b → IntervalIntegrable f volume a b ∧
      (∫ t in a..b, f t) ≤ m) :
    Under f m where
  interval a b := (le_total a b).elim (fun k => (h _ _ k).1) (fun k => (h _ _ k).1.symm)
  le a ha := (h (-a) a (by linarith)).2

variable [LMS.JTheory.{0}]

private lemma sky_toll [HaveSun] {R : Arith} [R.Full]
    {N : Sky finiteKit R} (G : GLift N) [G.Good]
    (v : R.Place)
    (D E : ALab finiteKit)
    (x : State (N.loc v) D.lab) (hx : Soft D x)
    {K : GField} (A : K.G → D →+ E)
    (X : Row R.B) {w : ℝ} {P : Profile K.G → X.bdl.Cut}
    (hs : IsSlots X.bdl 1 w P)
    {b} (I : FBand b) (c : K.G → ℝ) (hc : 0 ≤ c)
    (hw : (coat I c).mass ≤ w) (κ : ℝ) (hk : 0 ≤ κ) :
    let Y := G.row 1 (D.prod E).lab
    let z := v.system.mul (A := X) 0 (G.loc 1 v (x ⊗ₑ (0 : State _ E.lab)))
    let marks := fun i => (markers G).mark (graph D E (A i))
    Under (fun r => v.canSun.ticks (X * Y) z (⨆ i, strike X.bdl Y.bdl P I marks c κ r i))
      (X.dim * (lon x / √(log (Nat.card E)))) := by
  intro Y z marks
  refine under_of fun t u h => ?_
  let s := (√(log (Nat.card E)))⁻¹
  have h0 : 0 ≤ s := by unfold s; positivity
  let k := G.gen 1 (anchor N.gen D.lab s)
  let e := duet (G.regs 1).toSGFun D E
  let M i := G.gen 1 (readLine N.gen (graph D E (A i)) s)
  have hz : R.generic.act e (R.generic.mul 0 k) = R.generic.mul 0 k := by
    rw [← (G.gen 1).map_zero (D.lab.prod E.lab)]
    exact duet_fixed _ D E (anchor_turn _ D E h0)
  obtain ⟨f,hr,hf,inv⟩ := strike_reel X Y I M hs hc hk hw hz
    (fun i => duet_fixed _ D E (graph_turn _ D E (A i) h0)) h
  let path (r : ℝ) := ⨆ i, strike X.bdl Y.bdl P I marks c κ r i
  obtain ⟨hi,he⟩ := v.canSpec.ticks_path z f h hr (g := path) hf
  refine ⟨hi,he.symm.trans_le ?_⟩
  rw [Row.dim_mul,show Y.dim = 1 from G.dim ..,mul_one]
  apply mul_le_mul_of_nonneg_left _ X.dim_pos.le
  rw [div_eq_inv_mul]
  refine pay_double v.canSun (G.loc 1 v) D E f k v.canSun.laws s ?_ inv x hx
  let := G.blue
  exact print_earn _ (G.loc 1 v) (G.gen 1) v.canSun.laws
    (fun t => by rw [G.solar,(N.sun v).map_anchor]) ((N.sun v).rate_target _) s

theorem tollAPI [EmCoreTheorem] [SensorAPI] [Digit.API] : TollAPI where
  toll := by
    intro _ B _ _ _ N G M hg hv p ℓ m _ hm D E hD _ t ht _ A X _ _ hs _ I c hc hw κ hk
    let := G.blue
    let S := Physical.model (M.prime p)
    have hs' : S.Valid 1 :=
      Physical.valid (hv.good_prime trivial) zero_lt_one (hv.rate_loc (B.prime p))
    have ok := SensorAPI.ok S hs' (ℓ := ℓ) hm ht
    let x := sensor S ℓ m t D
    have soft : Soft D x := by
      refine ⟨ok.emits hD, ?_⟩
      simpa [Low] using (ok.caps hD).low
    have eq : lon x = log (Nat.card D) * t := by
      rw [show lon x = _ from ok.earnings hD, hv.rate_loc,one_mul,mul_comm]
      rfl
    rw [← eq]
    exact sky_toll G (B.prime p) D E x soft A X hs I c hc hw κ hk

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
