module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.JogKit
public import OAI.NumberTheory.Langlands.LatticeModifications.HatchWeather
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate
import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.RectsJog
import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.TenderSlide
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Clear skies for an actual plate

When the tender agenda is concrete at an Outpost with the Echo
credential, a path allows transfer of **every** record at once. The
threshold for refinement is even uniform over words (covered by the
current Face), not just over time in a single year-sequence of words.
This file proves the needed forecast. Use with `Plate.ClearSkies` and
payment transport in `Author.Album.Transit`.

* Rectangle movement: change of poses using JogKit; exact rectangle
  equality (year clocks are constant for this purpose).
* Numerical threshold: allow one tier enlargement, and account
  for schedule price change. Clutch factor (clock volume of
  color displacement) depends only on slots, not on colors,
  word lengths, signs or other parameters of a word.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Author Query Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {f : Face} {J : ℕ → S.Jog} {y y' : ℕ → S.QuakeShape} {B : Backdrop}

namespace FieldSetup.Jog

private def motion (J : S.Jog) (p : Nat.Primes) : S.Leg → ℝ :=
  match J with
  | .still | .cross .. => 0
  | .cw _ _ i => fun k => -(if k = i then Real.log (p : ℝ) else 0)
  | .ccw _ _ i => fun k => if k = i then Real.log (p : ℝ) else 0

private lemma Color.matches_motion {J : S.Jog} {s r a b} (h : J.Color p s a r b) :
    b = S.clock.shift (motion J p) a := by
  funext k
  unfold ClockData.shift
  cases J
  · rw [h.2]
    cases k.1 <;> exact (add_zero _).symm
  · rw [h.2.2]
    cases k.1 <;> exact (add_zero _).symm
  · rw [h.2.2 k, sub_eq_add_neg]
    cases k.1 <;> simp [motion, ClockData.extend]
  · rw [h.2.2 k]
    cases k.1 <;> simp [motion, ClockData.extend]

end FieldSetup.Jog

private lemma Author.Path.slides {l : S.Scope p} {t : Terrain l y} {u : Terrain l y'}
    (h : Path f t u J f.slots) :
    t.sched.Slides u.sched f (fun j => (J j).motion p) where
  ref := rfl
  color _ ha := ((h.runs _ (Finset.mem_image_of_mem _ ha)).color _ ha rfl).matches_motion

namespace Terrain

variable [GenericKit.{0}] [VelocityKit.{0}] [JogKit] (o : Outpost B)
    {l : S.Scope o.p} {t : Terrain l y} {u : Terrain l y'}

private lemma transfer (echo : o.choir.Echo) (h : Path f t u J f.slots) (n : ℕ) :
    ∃ m, ∀ w : Sigils, w.forget.face ⊆ f →
      ∀ b, tender o t w m b → tender o u w n b := by
  -- Pay for every possible slot displacement at once
  let v (Z : Finset ℕ) : ℝ := ∏ i ∈ Z, S.clock.vol ((J i).motion o.p)
  have hprice : ∀ᶠ m in atTop, ∀ Z : ↥(f.slots.powerset), toll m ≤ toll n / v Z := by
    rw [eventually_all]
    intro Z
    have hv : 0 < v Z := Finset.prod_pos fun _ _ => S.clock.vol_pos _
    obtain ⟨k, -, hk⟩ := exists_toll_lt (div_pos (toll_pos n) hv) 0
    exact (eventually_ge_atTop k).mono fun _ e => (toll_anti e).trans hk.le
  obtain ⟨m, hp, hm⟩ := (hprice.and (eventually_ge_atTop (n+1))).exists
  refine ⟨m, fun w hw b hb => ?_⟩
  have slots : w.forget.slots ⊆ f.slots := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image_of_mem _ (hw (Finset.mem_image_of_mem _ ha))
  refine tender_slide o h.slides hw (Nat.le_of_succ_le hm) ?_
    (hp ⟨_, Finset.mem_powerset.mpr slots⟩) hb
  -- Any billed rectangle at the jogged terrain has an old presentation
  -- at one tier larger (as in Terrain.RectsJog).
  have c : Covers f t u J w.forget.slots :=
    JogKit.covers ⟨h.src, h.tgt, slots, fun _ hj => h.runs _ (slots hj)⟩
  rintro _ ⟨z, ⟨hz, off⟩, rfl⟩
  apply rects_mono o _ _ hm
  obtain ⟨x, e, k⟩ := c.backward z
  exact ⟨x, ⟨k _ hz, e.offset.symm ▸ off⟩, (c.echo e).rect_word o echo hw⟩

end Terrain

namespace Place.Actual

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [QLinear B.N]
    [VelocityKit.{0}] [JogKit] {g : Foundry B S}
    (m : Actual B p) (h : m.Polished) (s : g.Shop)

public theorem forecast (echo : m.outpost.choir.Echo)
    {l : S.Scope p} {t : Terrain l y} {u : Terrain l y'}
    (path : Path f t u J f.slots) :
    (m.plate h s l).Forecast f t u := by
  intro n
  obtain ⟨k, hk⟩ := Terrain.transfer m.outpost echo path n
  exact ⟨k, fun w hw b hb single => hk w hw b (hb single)⟩

public theorem clearSkies (echo : m.outpost.choir.Echo) (l : S.Scope p) :
    (m.plate h s l).ClearSkies := by
  intro _ _ _ j J _ _ ht hu slots run
  refine m.forecast (J := fun _ => J) h s echo ⟨ht, hu, Finset.Subset.refl _, ?_⟩
  simpa only [slots, Finset.mem_singleton, forall_eq] using run

end Place.Actual
end OAI.NumberTheory.Langlands.LatticeModifications
