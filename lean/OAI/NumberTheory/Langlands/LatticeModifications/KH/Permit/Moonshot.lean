module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Coat
public import OAI.NumberTheory.Langlands.LatticeModifications.Podium.Escort
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Seal
import OAI.NumberTheory.Langlands.LatticeModifications.Overtake
import OAI.NumberTheory.Langlands.LatticeModifications.Oath
import OAI.NumberTheory.Langlands.LatticeModifications.Jubilee
import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Color

/-!
# Coat from the finite crown

Form twins as follows. Work at the given speed where rational.
Otherwise choose a rational-speed fleck to overtake the given real
one at small yaw cost on the prescribed widths. Calibrate and issue
the twin *there*. Pay the primary salary too: moving back to the
original speeds preserves soak (a geometric bound by contact),
and we don't require the primary to satisfy its own calibration
identity. Issue over the same campaign -- in particular, salary
retains incidences with the same vertical cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
  [Serre.Available.{0}] {D : Daylight S} {c : Census}
  [PrintedKit] [SprintKit]

lemma Permit.from_stamps (P : Permit D c h) (post : Post D (c.emblem l) h)
    (v : Stay h.plate U y)
    {j} {φ : Fleck (fun i => (v.T i).venue) j} {a}
    (morn : Morning D U v.T v.g φ a)
    (r : I → Ribbon m.outpost S) (zero : ∀ i w, r i 0 w = ⊥)
    (mark : ∀ {x b A p}, XP.Live v.g a x b → 0 < b → Tier v.d v.g 0 x A p →
      WaxYears v.d v.T φ b (fun i => r i b (glyph v.d A i))) :
    ∃ R : Province l, ∀ n, Podium.Twinning D (c.emblem l) v j R r n a
      (fun _ b => φ.blot.rent b) := by
  have ss : {j} ⊆ v.f.slots := morn.slots ▸ Finset.image_subset_image v.sub
  have good := v.final.inSeason j (ss (Finset.mem_singleton_self _))
  let g : Rise l Unit := ⟨fun _ => y j,fun _ => good.legal.neutral⟩
  let G := Rise.Guard.one g y j rfl
  obtain ⟨d,k,auth,fit,fin⟩ := Census.issue_rise P.basic (G.tags v.t.venue)
    (fun _ => good.standard) (fun _ => good.divided)
  have near : Terrain.NearFit v.f v.t {x | (c.emblem l).OpenAt
      (k.province.legend y j) x.venue} := by
    intro J V T ae cl
    filter_upwards [ae, G.steady cl.venue ss d.stamp fin fit] with i hi st
    exact Crown.province_openAt auth j _ ⟨rfl, st fun _ hs => (hi.inSeason _ (ss hs)).standard⟩
  have holds : Holds (c.emblem l) v.d v.T v.f k.province j := by
    have := P.estate
    refine ⟨k.province_honest, ?_⟩
    filter_upwards [near.after (b := .id U) (E := v.d.epoch) v.climate v.winter]
    rintro i ⟨_,op,f,cl⟩
    exact ⟨_,f,cl,op⟩
  have lim : Venue.Limit U {j} (fun i => (v.T i).venue) v.t.venue :=
    fun _ hj => v.climate.venue _ (ss hj)
  refine ⟨k.province, ?_⟩
  intro n X δ hδ
  have expose := morn
  obtain ⟨p₀, slot, o, N, x, K, R, ⟨reads, syn⟩, comp, hues, pos, speed, wide⟩ := expose

  -- Twin speed, to overtake on the given width tests
  obtain ⟨w, N', ra, le, bd, -⟩ :
      ∃ w : S.clock.Panel → ℝ,
        S.clock.Native p ((y j).order false) w ∧ AllQuot w ∧ φ.blot.w ≤ w ∧
        (∀ x ∈ X, ∀ z, XP.Live v.g a x z →
          ∀ i, (z : ℝ) * w i ≤ ((z + δ : ℚ) : ℝ) * φ.blot.w i) ∧
        (AllQuot φ.blot.w → w = φ.blot.w) := by
    -- When rational already we use the same speed.
    by_cases hq : AllQuot φ.blot.w
    · refine ⟨_, N, hq, le_rfl, ?_, fun _ => rfl⟩
      exact fun _ _ _ _ i => mul_le_mul_of_nonneg_right
        (Rat.cast_le.mpr (le_add_of_nonneg_right hδ.le)) (pos.le.trans (speed i))
    · obtain ⟨w, nat, rat, inc, cost⟩ := request_speed N v.g a X hδ
      refine ⟨w, nat, ?_, inc, cost, fun h => (hq h).elim⟩
      intro i
      obtain ⟨q, eqv⟩ := rat i
      exact ⟨q, eqv.symm⟩

  -- The calibrated site
  let ψ := φ.driven w
  have dawn : ψ.FirstLight U x := ⟨reads, syn⟩
  have speed' i := (speed i).trans (le i)
  have mt : Morning D U v.T v.g ψ a :=
    ⟨p₀, slot, o, N', x, K, R, dawn, comp, hues, pos, speed', wide⟩
  obtain ⟨tw, re, paying, soak⟩ := P.beaming.site (fun _ => o) auth rfl lim fit dawn pos speed'
    comp N' ra
  have pay := paying.mono Set.Subset.rfl wide.le

  -- Pay our primary salary
  let own := {tw with R := fun _ => φ.blot.rent}
  have pay' : own.Pays K a false :=
    ⟨pay.pos, pay.bounds, pay.mem, pay.live,
      φ.blot.rent_continuous.comp continuous_snd, by intro bad; contradiction,
      fun _ => φ.blot.rent_zero P.dim.ne'⟩
  have season := v.winter.mono v.sub
  have cn : Canton D (c.emblem l) v j own r n a false :=
    ⟨P.seal_fief morn v.valid season pay' comp.1 hues
      (φ.soaked_of_driven le soak) rfl _ r zero
      (fun l p t => mark l p (t.drop (Nat.zero_le _))), holds⟩

  -- Issue the twin campaign; finally invoke the overtaking estimate
  have tz (i u) : waxSeal m v.T ψ i 0 u = ⊥ := by simp [waxSeal]
  refine ⟨own, tw, waxSeal m v.T ψ, rfl, rfl, post cn,
    ⟨P.seal_fief mt v.valid season pay comp.1 hues soak re _ _ tz
      (fun l p t => (P.seal_era mt v.valid season t.load l p).1), holds⟩, ?_⟩
  intro d _ x hx z live live'
  exact P.overtake (w := w) (z' := z+δ) morn live (le_add_of_nonneg_right hδ.le) (bd x hx z live)
    zero tz
    (fun pos ↦ fun t ↦ ⟨mark live pos (t.drop (Nat.zero_le _)),
      (P.seal_era mt v.valid season t.load live' (add_pos pos hδ)).1⟩)
    (fun _ => d)

theorem Permit.coated (P : Permit D c h) (post : Post D (c.emblem l) h)
    (escort : Podium.Escort D (c.emblem l) h) :
    Coat D h := by
  intro I U y v j φ a e r morn ww zero mark n
  obtain ⟨_, twin⟩ := P.from_stamps post v morn r zero mark
  exact escort (twin n) ww

end OAI.NumberTheory.Langlands.LatticeModifications.KH
