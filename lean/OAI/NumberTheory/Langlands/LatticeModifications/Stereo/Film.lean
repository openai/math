module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Radio
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Campaign

/-!
# Actual campaign certificates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open CategoryTheory.Langlands

open Anchor Almanac Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable [GenericKit.{0}] {o : Outpost B}

namespace Sight

variable (z : Sight s o.sys) (W : ℝ)

abbrev Coupon := Sb (win W (o.bundle S z.w))

structure Film where
  take : z.Coupon W → z.eye

namespace Film

variable {z W} (f : z.Film W)

structure Exposed : Prop where
  dark (p q) : f.take (p ⊔ q) = f.take p ⊓ f.take q
  price (p) : gap ⊤ (f.take p) = rk p / W
  reduce (p) : f.take (genRed W p) = z.seal p

abbrev camera : Camera (z.Coupon W) where
  C := _
  src := _
  dst := _
  feed := z.shot.feed
  plate p := z.glare (f.take p)
  zoom := z.factor / W

variable {f}

lemma Exposed.white (h : f.Exposed) : f.take ⊥ = ⊤ := by
  have p := h.price ⊥
  rw [Sb.rk_bot, zero_div, gap_eq_zero] at p
  exact top_le_iff.mp p

lemma Exposed.speak (h : f.Exposed) (p) :
    f.camera.shoot (genRed W p) = z.speak p :=
  congrArg z.light (h.reduce p)

lemma Exposed.good (h : f.Exposed) (hz : z.On) (e : z.shot.feed.Epic) : f.camera.Good where
  epic := e
  white := Eq.trans (congrArg z.glare h.white) z.glare_top
  dark p q := Eq.trans (congrArg z.glare (h.dark p q)) (z.glare_inf ..)
  price p := by
    change gap ⊤ (z.glare _) = rk p * (z.factor / W)
    rw [← z.glare_top, hz.glare_gap, h.price, div_mul_eq_mul_div, mul_div_assoc]

end Film
end Sight

variable {I : Type}

abbrev Actual (s : g.Shop) (o : Outpost B) (I : Type) :=
  Radio s (fun _ : I => o.sys)

namespace Actual

abbrev Films (z : Actual s o I) (W : I → ℝ) := ∀ i, (z i).Film (W i)

namespace Films

variable {z : Actual s o I} {W : I → ℝ}
variable {l : S.Scope o.p} {a : S.QuakeShape} {b : Banner l a}
variable {T : I → Terrain l (fun _ => a)} {x y : I → Sigils}

abbrev cameras (f : z.Films W) := fun i => (f i).camera

variable [Serre.Available.{0}]

abbrev fee (z : Actual s o I) (T : I → Terrain l (fun _ => a)) :=
  fun i => (T i).unit B.gears (z i).w

structure Primed (f : z.Films W) (U : UFrame I) (T : I → Terrain l (fun _ => a)) (m : ℝ)
    : Prop where
  pos : ∀ᶠ i in U.f, 0 < W i
  exposed : ∀ᶠ i in U.f, (f i).Exposed
  epi : ∀ᶠ i in U.f, (z i).shot.feed.Epic
  rate : z.Metered U (fee z T) m

structure Reads (f : z.Films W) (U : UFrame I)
    (P : Placard o b T (z.parcels x y)) (μ m : ℝ)
    (k : Plaque S → (z.table U).Result) : Prop where
  primed : f.Primed U T m
  gross (Ω) : gap ⊤ (k Ω) ≤ budget μ Ω * m
  test (Ω d) : Banner.Plaint.Good d U Ω →
    ∃ p : z.Domain, (z.table U).vote p = k Ω ∧
      Tendsto (fun i => (f i).camera.miss (p i) (P.saleW W d i)) U.f (𝓝 0)

structure Plays (f : z.Films W) (U : UFrame I)
    (P : Placard o b T (z.parcels x y)) (μ m : ℝ)
    (k : Plaque S → (z.table U).Result) : Prop
    extends f.Reads U P μ m k where
  split (Ω) (p : Finpartition Ω) : k Ω = p.parts.inf k

variable {f : z.Films W} {U : UFrame I}
variable {P : Placard o b T (z.parcels x y)} {μ m : ℝ}
variable {k : Plaque S → (z.table U).Result}

omit [Serre.Available.{0}] in
lemma Primed.well (h : f.Primed U T m) (x y : I → Sigils) :
    Cameras.Well f.cameras (widthTariff o T (z.parcels x y) U W) m where
  nonneg := ge_of_tendsto h.rate.rate (by
    filter_upwards [h.rate.pos, h.rate.on] with _ hp he using mul_nonneg hp.le he.nonneg)
  fee := h.pos.mono fun _ p => mul_pos (Terrain.unit_pos ..) (p.trans_le (le_max_left ..))
  good := by
    filter_upwards [h.exposed, h.rate.on, h.epi] with _ a b c using a.good b c
  scalar := by
    refine h.rate.rate.congr' ?_
    filter_upwards [h.pos] with i e
    change _ = fee z T i * max (W i) 0 * ((z i).factor / W i)
    rw [max_eq_left e.le, mul_assoc, mul_div_cancel₀ _ e.ne']

variable {u : Plaque S → z.Domain}

lemma Reads.covers (h : f.Reads U P μ m k) (a : ∀ Ω, (z.table U).vote (u Ω) = k Ω) :
    Covers P U μ m f.cameras u where
  well := h.primed.well ..
  gross Ω := by
    have c := (z.table U).price h.primed.rate.ok (u Ω)
    rw [a] at c
    exact (Cost.of_tendsto c).relax (h.gross Ω)
  test Ω d hd := by
    obtain ⟨p, e, t⟩ := h.test Ω d hd
    have b := (z.table U).merit h.primed.rate.ok (u Ω) p
    rw [a, e, gap_self] at b
    have c := b.add t
    rw [add_zero] at c
    exact (Cost.of_tendsto c).smaller (Eventually.of_forall fun i => (f i).camera.regret ..)

lemma Plays.campaign (h : f.Plays U P μ m k) (a : ∀ Ω, (z.table U).vote (u Ω) = k Ω) :
    Campaign P U μ m f.cameras u where
  toCovers := h.toReads.covers a
  split Ω p := by
    apply ((z.table U).agrees h.primed.rate.ok _ _).mpr
    rw [a, (z.table U).infs h.primed.rate.ok, show (fun j => (z.table U).vote (u j)) = k
      from funext a]
    exact h.split Ω p

lemma Reads.deploys (h : f.Reads U P μ m k) (hm : 0 < m) : P.Deploys U μ W := by
  choose u a using fun Ω => (z.table U).surjective h.primed.rate.ok (k Ω)
  exact (h.covers a).deploys hm

lemma Primed.speak (h : f.Primed U T m) (p : z.Cut) :
    z.speak U p = (z.table U).vote (fun i => (f i).camera.shoot (genRed (W i) (p i))) :=
  (z.table U).congr h.rate.ok (h.exposed.mono fun i e => (e.speak (p i)).symm)

lemma Plays.says [U.CI] (h : f.Plays U P μ m k) (w : Tendsto W U.f atTop)
    (r : P.Redeemed U μ) {p : Plaque S → z.Cut} (a : ∀ Ω, P.Earns U Ω (p Ω)) :
    z.Says U p k := by
  intro Ω
  choose u e using fun Ω => (z.table U).surjective h.primed.rate.ok (k Ω)
  simp only [h.primed.speak, ← e Ω]
  exact (z.table U).hears_charge h.primed.rate.ok _ _ _ ((h.campaign e).charges w r a Ω)

end Films
end Actual

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
