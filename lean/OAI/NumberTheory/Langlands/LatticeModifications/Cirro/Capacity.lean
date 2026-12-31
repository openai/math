module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cirro.Gust
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.Settlement

/-!
# How much a sniff payment weighs

At that appointment's palette/width.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cirro
open Filigree Wall Supply KH Filter PIT Moray Anther
open scoped _root_.Topology

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}
  {I : Type} {U : UFrame I} {d : Deck U} {u : Face}
  {D : Daylight S} {r : Reservoir} {c : Census} {P : Pantry g}
  {x : Qty} {b : ℚ} {A : I → Tokens} {m : I → Marker}
  {p : S.FanMap}
  {v : I → Ribbon o S}

omit [VelocityKit] in
/-- Pigment evaluation on our test tiers. -/
lemma tincture (t : Terrain l y) (valid : d.Valid) (tier : Tier d f 3 x A m) :
    Tendsto (fun i => t.sched.pigment (glyph d A i).forget) U.f
      (𝓝 (t.sched.paint f (fun j => x j))) := by
  have ww := (tier.width.to_approach rfl).tendsto
  have widths :
      Tendsto (fun i (j : f) => ((A i).pay.width j : ℝ)) U.f
        (𝓝 (fun j => x j)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    refine valid.pay (tier.allowed.valid.and tier.plain) _ ?_
    exact (Rat.continuous_coe_real.tendsto _).comp (tendsto_pi_nhds.mp ww j)
  refine (((t.sched.paint f).continuous_of_finiteDimensional.tendsto _).comp widths).congr' ?_
  filter_upwards [tier.plain, tier.allowed.fits, tier.width.current] with i h k r
  simp only [glyph, letters, Badges.forget_withZoom, h.base]
  exact t.sched.paint_width (h.face k r)

variable [Serre.Available.{0}]

omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma color {α : Type} [TopologicalSpace α] {R : α → ℝ → ℝ} {d : I → α} {a : α}
    (cont : Continuous (Function.uncurry R))
    (dye : Tendsto d U.f (𝓝 a)) (b : ℝ) :
    Tendsto (fun i => R (d i) b) U.f (𝓝 (R a b)) :=
  (cont.tendsto (a, b)).comp (dye.prodMk_nhds tendsto_const_nhds)

lemma rated {Q : Province l} {s : Site Q} {a : ℚ}
    (fee : Fief D s d (fun _ => t) f j a v 3)
    (valid : d.Valid) (tier : Tier d f 3 x A m)
    (live : XP.Live f a x b) (pos : 0 < b) :
    Tendsto (fun i => rk (v i b (glyph d A i)) / t.unit B.gears (glyph d A i)) U.f
      (𝓝 (s.R (t.sched.paint f (fun j => x j)) b)) := by
  obtain ⟨_, -, pays, -⟩ := fee.pays
  obtain ⟨_, _, _, en⟩ := fee.secured
  have col := color pays.cont (tincture t valid tier) b
  simpa only [sub_add_cancel, zero_add] using (en.secures live pos tier).rank.add col

lemma capacity (fuel : Moray.Fuel D r c o l)
    (gate : P.Gate r K t f j) (age : Berth t f u d)
    (pay : (P.district D p).Paid d (fun _ => t) f j K v)
    (tier : Tier d f 3 x A m) (live : XP.Live f (P.rate D K) x b) (pos : 0 < b) :
    Tendsto (fun i => rk (v i b (glyph d A i)) / t.unit B.gears (glyph d A i)) U.f
      (𝓝 (P.tariff t f p x b)) := by
  obtain ⟨_, -, cut, k, ok⟩ := fuel.issuer gate.valid.ordinary 0
  obtain ⟨z, az⟩ := gate.valid.ready p
  obtain ⟨-, fees⟩ := fuel.oriel.redeem (gate.campaign fuel age p) pay
    (fuel.shows gate.valid cut ok az)
  let s := P.site k p z 1
  have fee : Fief D s d (fun _ => t) f j (P.rate D K) v 3 := fees 1
  exact rated fee age.under.valid tier live pos

end OAI.NumberTheory.Langlands.LatticeModifications.Cirro
