module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Charged
import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Market.Redeem

/-!
# Sliding estimates
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

theorem sliding : Theorem := by
  constructor
  intro E _ _ _ L _ _ _ M _ _ _ n C H K V hc hv mass m b means av fin D e B hB
    hi lo cert x
  let W : Market E L M n :=
    ⟨C,H,K,piece K V hv,hc,mass,(fun i => bil (m i)),means,fin,bil D,bil e,B,hB,hi,lo,
      0,le_rfl,0,(fun i => (piece K V hv i).total),by simp,
      (fun _ _ _ _ => 0),(fun _ _ _ => continuous_const),by simp,by
        have z : pinPenalty (fun x => C.pressure (H x)) C.mass
            (fun i x => bil (m i) x) 0 0 (fun _ _ _ _ => 0) = 0 := by
          funext x p q i l
          simp [pinPenalty]
        rw [z]
        exact cert⟩
  exact ⟨W.finite rfl x, fun a => W.plain rfl x a b av⟩

theorem chargedSliding : ChargedTheorem := by
  constructor
  intro E _ _ _ L _ _ _ L' _ _ _ n C H K V hc mass m means fin D e B hB hi lo
    M hM c y totals pin cont mp cert
  let W : Market E L L' n :=
    ⟨C,H,K,V,hc,mass,(fun i => bil (m i)),means,fin,bil D,bil e,B,hB,hi,lo,M,hM,c,y,
      totals,pin,cont,mp,cert⟩
  exact W.charged
