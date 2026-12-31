module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Bill.Panel
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Radio
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Calibration

/-!
# Recover the glared predicate behind a bill

This applies the pull-back lemma to the bill of an arithmetic
sticker. We assume an infimum-preserving seal (rank-year battery
exposure); in the stationary application this is immediate.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Radio

open Almanac Filter _root_.Topology OrderDual Anchor Supply

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S}
  {s : g.Shop} {I : Type} {W : I → WireSys B.N}
  (z : Radio s W) (U : UFrame I)

abbrev bill : Bill I where
  toTable := z.table U
  src i := (z i).shot.load (z i).shot.src
  pole i := (z i).shot.feed

abbrev rem := remoteTariff S W (fun i => (z i).w) U

abbrev glow (p : z.Cut) (i : I) := (z i).glare ((z i).seal (p i))
abbrev charge (p : z.Cut) (i : I) := toDual (z.glow p i)
abbrev sale (p : z.Cut) := (z.bill U).ledger.val (z.charge p)

variable (f : I → ℝ) (m : ℝ)

structure TrueMeter : Prop extends z.Metered U f m where
  epi : ∀ᶠ i in U.f, (z i).shot.feed.Epic
  meet (i) (p q : (z i).cut) :
    (z i).seal (p ⊔ q) = (z i).seal p ⊓ (z i).seal q

namespace TrueMeter
variable {z U f m} (h : z.TrueMeter U f m) {p q : z.Cut} {x y : (z.rem U f).Space}
include h

lemma nonneg : 0 ≤ m :=
  ge_of_tendsto h.rate ((h.pos.and h.on).mono fun _ g => mul_nonneg g.1.le g.2.nonneg)

lemma clear : (z.bill U).Clear := ⟨h.ok,h.epi⟩

lemma earns (t : (z.rem U f).Tracks p x) :
    (z.bill U).ledger.Tracks (z.charge p) (z.sale U p) ∧
    rk (z.sale U p) = rk x * m := by
  have e : Tendsto (fun i => rk (z.charge p i) / (z.bill U).ledger.fee i)
      U.f (𝓝 (rk x * m)) := by
    refine (t.tendsto_rk.mul h.rate).congr' ?_
    filter_upwards [h.pos,h.on] with i pos on
    dsimp only [charge,glow,rem,remoteTariff,Bill.ledger]
    rw [Bill.price, ← (z i).glare_top, on.glare_gap, Sight.seal_price,
      div_one,max_eq_left pos.le,← mul_assoc,div_mul_cancel₀ _ pos.ne']
  have paid := (Tariff.paid_iff ..).mpr ⟨_,e⟩
  exact ⟨paid.tracks,tendsto_nhds_unique paid.tracks.tendsto_rk e⟩

lemma earns_sup (t : (z.rem U f).Tracks p x) (u : (z.rem U f).Tracks q y) :
    z.sale U (p ⊔ q) = z.sale U p ⊔ z.sale U q := by
  have e : z.charge (p ⊔ q) = z.charge p ⊔ z.charge q :=
    funext fun i => congrArg toDual ((congrArg _ (h.meet ..)).trans ((z i).glare_inf ..))
  rw [sale,e]
  exact ((h.earns t).1.sup (h.earns u).1).2

lemma earns_le (t : (z.rem U f).Tracks p x) (u : (z.rem U f).Tracks q y)
    (e : x ≤ y) : z.sale U p ≤ z.sale U q := by
  rw [← gap_eq_zero, gap_eq,← h.earns_sup t u,
    (h.earns (t.sup u)).2,(h.earns u).2,sup_eq_right.mpr e, sub_self]

lemma split {a : Plaque S → z.Cut} {x : Plaque S → (z.rem U f).Space}
    (t : ∀ Ω, (z.rem U f).Tracks (a Ω) (x Ω))
    {μ} (s : Mask.Split x μ) :
    Mask.Split (z.sale U ∘ a) (fun Ω => m * μ Ω) := by
  obtain ⟨bot,join,bnd⟩ := Mask.split_iff.mp s
  refine Mask.split_iff.mpr ⟨?_,fun Ω Ω' => ?_,fun Ω => ?_⟩ <;>
    simp only [Function.comp_apply]
  · rw [← le_bot_iff, ← gap_eq_zero,gap_eq,sup_bot_eq,(h.earns (t _)).2,
        bot,Tariff.space_base,Tariff.space_base,zero_mul,sub_zero]
  · rw [← h.earns_sup (t Ω) (t Ω')]
    have u := (t Ω).sup (t Ω')
    exact le_antisymm (h.earns_le (t _) u (join ..).le) (h.earns_le u (t _) (join ..).ge)
  · rw [(h.earns (t Ω)).2,mul_comm]
    exact mul_le_mul_of_nonneg_left (bnd Ω) h.nonneg

variable [Serre.Available.{0}]

/-- Behind a bill which recovers full revenue across masks:
each glared invoice matches the billed kernel upon pullback. -/
theorem recovers {a : Plaque S → z.Cut} {x : Plaque S → (z.rem U f).Space}
    (t : ∀ Ω, (z.rem U f).Tracks (a Ω) (x Ω))
    {μ} (s : Mask.Split x μ) {k} (v : z.Says U a k)
    (r : Revenue k (fun Ω => m * μ Ω))
    (Ω) (b : z.Domain) :
    (z.table U).vote b = k Ω ↔
    Tendsto (fun i => rdist ((z i).shot.feed.pull (b i)) (z.glow (a Ω) i)) U.f (𝓝 0) := by
  have qi (Ω) : h.clear.entry (z.speak U (a Ω)) ≤ z.sale U (a Ω) :=
    (h.clear.tracks _).mono (h.earns (t Ω)).1
      (.of_forall fun i => Mor.push_le_iff.mp le_rfl)
  have axy : h.clear.entry (k Ω) = z.sale U (a Ω) :=
    congrFun (h.clear.recovers k _ _ _ r v (h.split t s) qi) Ω
  rw [← h.clear.iso.injective.eq_iff,axy]
  refine ((h.clear.tracks b).eq_iff (h.earns (t Ω)).1).trans
    (tendsto_congr' (.of_forall fun i => ?_))
  dsimp only [Bill.track,charge,Bill.ledger]
  rw [rdist_toDual, div_one]

end TrueMeter
end OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Radio
