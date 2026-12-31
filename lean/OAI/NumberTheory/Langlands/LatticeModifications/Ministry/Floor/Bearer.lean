module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Stable
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Readings

/-!
# Unary input to peak movement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open Pillar (Button Annual)
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

namespace Floor
variable (Q : Floor r h e) (d : Bool)

/-- A licensed unary move along the spire, paid by coupon. The white
representative allows assuming strictly legal directions. -/
structure Bearer {Y : I → Tokens} (x : Button M Y)
    (δ : S.clock.Pigment → ℝ) (b : e.P.O.Fee) : Prop where
  steady : Period.Steady (wing r s d) Y
  color : (Q.unary d).z Y = δ
  white : ∃ w, (wing r s d).F.White w ∧ (Q.unary d).annual.ink w = δ
  live : e.P.O.Live δ b
  coupon : (Q.unary d).Coupon Y b x

section
variable {Q d} {Y : I → Tokens} {x : Button M Y}
    {δ : S.clock.Pigment → ℝ} {b : e.P.O.Fee}

lemma slots_of_fits (fit : ∀ᶠ i in r.U.f, (Y i).Fits (wing r s d).F) :
    ∀ᶠ i in r.U.f, (Y i).onSlots {s.slot d} = Y i :=
  fit.mono fun _ h => Finset.filter_true_of_mem fun t ht => by
    have h' : t.slot ∈ (r.F.onSlots {s.slot d}).slots := h.1 t ht
    rw [Face.slots_onSlots] at h'
    exact (Finset.mem_inter.mp h').2


lemma Bearer.slots (g : Q.Bearer d x δ b) :
    ∀ᶠ i in r.U.f, (Y i).onSlots {s.slot d} = Y i :=
  slots_of_fits g.steady.fits

lemma Bearer.valid (g : Q.Bearer d x δ b) : e.P.O.Valid b :=
  g.live.valid

lemma Bearer.license (g : Q.Bearer d x δ b) (sound : (Q.unary d).Sound) :
    (Q.unary d).annual.License x e.P.O.native 0 δ b := by
  rw [← g.color]
  exact sound.license g.steady (g.color.symm ▸ g.live) g.coupon

lemma unary_setup (good : (Q.unary d).Good) : (Q.unary d).calendar.Setup where
  sound := good.sound
  window := good.imprint.pos
  area := .of_forall fun _ => one_pos
  year := (Q.unary d).D.epoch.eventually_iff
  sleeve := good.sleeve


lemma bearer_of_page {w} (hw : (wing r s d).F.White w)
    (y : PlainPage (wing r s d) Y) (wt : ∀ᶠ i in r.U.f, (Y i).width = w)
    (hb : e.P.O.Live ((Q.unary d).annual.ink w) b) (g : (Q.unary d).Coupon Y b x) :
    Q.Bearer d x ((Q.unary d).annual.ink w) b := by
  have t : (wing r s d).Attained (fun i => (Y i).width) ((wing r s d).here w) :=
    ⟨y.supports,tendsto_const_nhds.congr'
      (wt.mono fun _ e => congrArg _ e.symm)⟩
  refine ⟨⟨y, ?_⟩, ?_, ⟨w,hw,rfl⟩, hb, g⟩
  · rw [t.temper_eq]
    exact t
  · unfold Period.z Annual.z
    rw [t.temper_eq]
    rfl

variable [CouponKit.{1}]

lemma Bearer.raise (g : Q.Bearer d x δ b)
    (good : (Q.unary d).Good) (sound : (Q.unary d).Sound)
    {c} (hc : e.P.O.Live δ c) (le : b ≤ c) :
    ∃ y, (Q.unary d).annual.Beats x y ∧ Q.Bearer d y δ c :=
  ((CouponKit.outcomes (unary_setup good)).raise (sound.bid g.steady.toPlainPage) g.valid
    g.coupon le hc.valid).imp fun _ h =>
      ⟨h.1,g.steady,g.color,g.white,hc,h.2⟩

lemma exists_bearer (good : (Q.unary d).Good) (sound : (Q.unary d).Sound)
    {w : Qty} (hw : (wing r s d).F.White w)
    (step : Steps (wing r s d) w Y)
    (hb : e.P.O.Live ((Q.unary d).annual.ink w) b) :
    ∃ x : Button M Y, Q.Bearer d x ((Q.unary d).annual.ink w) b := by
  have y := PlainPage.ofSteps hw step
  exact ((CouponKit.outcomes (unary_setup good)).get (sound.bid y) hb.valid).imp fun _ =>
    bearer_of_page hw y step.width hb

end
end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
