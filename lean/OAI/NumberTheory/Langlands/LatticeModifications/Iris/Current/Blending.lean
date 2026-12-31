module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Billing
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.ReadAlong
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.BobbinUse
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.YearPrint

/-!
# Blending and timing on a wing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Ministry Worth Custodian Supply Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L} {r : PIT.Station I}
  {Q : Floor r h e}

namespace Current

variable {allows : Province l → Prop} (k : Current Q allows)
  [PrintingKit] {d : Bool} {F G : Filament I}
  (f : F.Red (wing r s d)) (g : G.Red (wing r s d))
  (z : (F.pair G F.m).Red (wing r s d))
  (fits : Fits (wing r s d) F.a F.m G.a)

local notation "H" => F.pair G F.m

include k f g z fits

lemma joint : (Q.unary d).Joint F.a G.a (H).a where
  left := k.plain f
  right := k.plain g
  product := k.plain z
  cat := fits.disj.mono fun _ hi => ⟨hi,rfl⟩
  lag := (PrintingKit.claims (k.valid d).printing).slow
    ((k.valid d).ord f) (k.plain g) fits

lemma cross : Custodian.Cross Q.D.epoch (Q.raw d) (Q.raw d) (Q.raw d)
    (fun a b c => a = c ∧ b = c) F.a G.a (H).a := by
  have j := k.joint f g z fits
  refine ⟨(PrintingKit.claims (k.valid d).printing).mul
    j.left j.right j.product j.cat, ?_⟩
  filter_upwards [k.bonus.same d,(k.quoted f).page,(k.quoted g).page,(k.quoted z).page,j.cat]
    with _ h a b c t using h _ _ _ a b c t.pay

lemma blend : (ask Q d F).Blends (ask Q d G) (ask Q d (H)) ((table Q).mul F G (H)) := by
  intro a b ha hb
  have x := (k.quoted f).use
  have y := (k.quoted g).use
  have u := (k.quoted z).use
  apply (k.quoted z).below_iff_light.mpr
  unfold ask
  rw [Atlas.fee_pay, Atlas.fee_pay, Atlas.fee_pay]
  refine (k.cross f g z fits).light x y u
    (x.panel ha.smallFee) (y.panel hb.smallFee) (u.panel (ha.smallFee.add hb.smallFee)) ?_
  rintro _ _ _ ⟨rfl,rfl⟩
  exact le_rfl

end Current
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
