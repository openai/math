module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fare
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Seat.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Carousel.Compare
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.Equip
import OAI.NumberTheory.Langlands.LatticeModifications.Silk

/-!
# Turnstile tariff by sponsorship and Records comparison
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith Supply KH Solo Filter
open scoped _root_.Topology

set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}


namespace FifeTune
open PIT

variable [OpenWater] {D : Daylight S} (tune : FifeTune W D)
    {P : Pulp W} {f : Face} {j : ℕ}

include tune

lemma turn {I : Type} {U : UFrame I} {d : Deck U} {m x A n B n'}
    (v : P.Awake) (rank : P.RankDeck f d m) (slots : f.slots = {j})
    (t : Tier d f 3 x A n) (t' : Tier d f 3 x B n')
    {p} (paid : P.seat.PaidOn f d m x p) :
    let fee w := rk (p w) / P.t.unit W.bg.gears w
    Tendsto (fun i => fee (glyph d A i) - fee (glyph d B i)) U.f (𝓝 0) := by
  obtain ⟨_, _, sq, lim⟩ := paid
  have h := (Carousel.switch (rank.age v) sq t t').sub
    ((lim _ _ t).sub (lim _ _ t'))
  have h' := h.mul_const P.vol
  rw [sub_self, sub_self, zero_mul] at h'
  apply h'.congr'
  filter_upwards [tune.tariff v.toViable rank slots t,
    tune.tariff v.toViable rank slots t'] with i e e'
  simp only [Seat.diff, e, e']
  have e (z w : ℝ) : z / (P.vol * w) * P.vol = z / w := by
    rw [mul_comm P.vol, ← div_div, div_mul_cancel₀ _ P.vol_pos.ne']
  rw [sub_sub_sub_comm, sub_sub_cancel, sub_sub_cancel, sub_mul, e, e]

theorem carousel [Dust.ChartKit] [Theme.GrowLaw]
    [W.Installed] [W.Equipped] [Solo.Desk W] : Carousel W D := by
  intro P f j a M cat c via sub slots mem stars s x b live pos I U d A B n n' u cov t t'
  have under := u.mono sub
  obtain ⟨m, ok, _⟩ := Theme.GrowLaw.extend under.valid under.nonempty (via.can under)
    ∅ (by simp) (by simp)
  have ne : f.Nonempty :=
    Finset.image_nonempty.mp (show f.slots.Nonempty by rw [slots]; simp)
  have rank : P.RankDeck f d m := ⟨⟨ne, under, cov⟩, ok⟩
  have wider : XP.Live f a x b := ⟨live.white, live.nonneg,
    live.le.trans (mul_le_mul_of_nonneg_right mem.2.le
      (Finset.sum_nonneg fun i _ => live.white.nonneg i))⟩
  have v := via.duty.toAwake
  have silk := (W.silk_actual P.p P.e).of_emb P.turn
  let p (l) : P.seat.Strand := cat l b
  have single (l) : P.seat.PaidOn f d m x (p l) := by
    obtain ⟨γ, vi, ho⟩ := stars l
    have r' : ({ P with turn := γ } : Pulp W).RankDeck f d m :=
      ⟨⟨ne, under, cov⟩, ok⟩
    have play : P.seat.Played f d m x b (cat l) :=
      tune.play (P := { P with turn := γ }) vi ho r' wider pos
    exact play.paidOn W.official (silk.conductive _) v.ready.toStaffed
  have paid := Seat.paidOn_family W.foundryReady v.ready (rank.age v) p s single
  simpa only [Finset.sup_apply] using tune.turn v rank slots t t' paid

end FifeTune

end OAI.NumberTheory.Langlands.LatticeModifications
