module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cirro.Capacity
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Richer
import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Aroma

/-!
# Proximity payments

How the distance between payments for a plaque and
one of its subplaques is charged to a difference of tariffs,
with limiting price independent of which licit payments were chosen.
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
  {p q : S.FanMap}
  {v w : I → Ribbon o S}

variable [Serre.Available.{0}]

structure Weather (D : Daylight S) (r : Reservoir) (c : Census)
    (o : Outpost B) (l : S.Scope o.p) : Prop where
  fuel : Moray.Fuel D r c o l
  up : FinUp D o l
  temp : Temperate o D (c.emblem l)
  rich : Abundant o D (c.emblem l)

variable {L R ε : ℝ}

omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma price {ι : Type} {α : ι → Type*} [∀ i, Lattice (α i)] [∀ i, Ranked (α i)]
    {h : Filter ι} {v w : ∀ i, α i} {u : ι → ℝ}
    (ahead : Tendsto (fun i => gap (v i) (w i) / u i) h (𝓝 0))
    (part : Tendsto (fun i => rk (v i) / u i) h (𝓝 L))
    (full : Tendsto (fun i => rk (w i) / u i) h (𝓝 R)) :
    Tendsto (fun i => rdist (v i) (w i) / u i) h (𝓝 (R - L)) := by
  have fn := (full.sub part).add (ahead.add ahead)
  rw [add_zero, add_zero] at fn
  refine fn.congr (fun i => ?_)
  unfold rdist gap
  rw [inf_comm (w i) (v i)]
  ring

lemma proximity (we : Weather D r c o l)
    (gate : P.Gate r K t f j) (age : Berth t f u d)
    (tier : Tier d f 3 x A m) (live : XP.Live f (P.rate D K) x b) (pos : 0 < b)
    (pay : (P.district D p).Paid d (fun _ => t) f j K v)
    (pay' : (P.district D q).Paid d (fun _ => t) f j K w)
    (sub : p.Sub q)
    (cost : P.tariff t f q x b - P.tariff t f p x b < ε) :
    ∀ᶠ i in U.f, rdist (v i b (glyph d A i)) (w i b (glyph d A i)) /
      t.unit B.gears (glyph d A i) < ε := by
  have ahead := ahead_three we.up we.temp we.rich
    (gate.campaign we.fuel age p) pay
    (gate.campaign we.fuel age q) pay'
    (fun _ _ => P.L.toll_sub sub _) live live tier
  have near := price ahead
    (capacity we.fuel gate age pay tier live pos)
    (capacity we.fuel gate age pay' tier live pos)
  exact near.eventually (gt_mem_nhds cost)

variable {W : WireSys B.N} {turn : W.Emb o.sys}

/-- Move a sniff across a shared sleeve with sufficiently small price
relative to both plaques. -/
lemma waft (we : Weather D r c o l) (gate : P.Gate r K t f j)
    (live : XP.Live f (P.rate D K) x b) (pos : 0 < b)
    (sniff : Sniff P D K t f j p turn (ε/3) x b)
    {s : S.FanMap} (sub : s.Sub p) (sub' : s.Sub q)
    (cost : P.tariff t f p x b - P.tariff t f s x b < ε/3)
    (cost' : P.tariff t f q x b - P.tariff t f s x b < ε/3) :
    Sniff P D K t f j q turn ε x b := by
  obtain ⟨_,_,_,_,_,_,_,age,pay,tier,evidence⟩ := sniff
  obtain ⟨_, small⟩ := gate.serve we.fuel s
  obtain ⟨_, fixed⟩ := gate.serve we.fuel q
  refine ⟨_,_,_,_,_,_,_,age,fixed.paid age,tier,
    evidence.change (δ := ε/3+ε/3) ?_ (by linarith only)⟩
  filter_upwards [
    proximity we gate age tier live pos (small.paid age) pay sub cost,
    proximity we gate age tier live pos (small.paid age) (fixed.paid age) sub' cost'
  ] with i left right
  rw [rdist_comm] at left
  exact plus (t.unit_pos ..) left right le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Cirro
