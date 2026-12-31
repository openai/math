module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slam.Daystar
public import OAI.NumberTheory.Langlands.LatticeModifications.Slam.Ribbon

/-!
# All-positive counterpart of any left paint
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slam

set_option autoImplicit false

open Filter
open scoped _root_.Topology

open Filigree Clearance Anchor Supply Moray Stereo
open ArithmeticShtukas Choreo Latitude

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {s : Slate S} {g : Rise l Unit}

namespace Event
variable (e : Event s g) (r : Ribbon s)

abbrev studio (salon : Salon g) (a : ℚ) : Plaza.Vineyard g :=
  { e.site salon a with θ := e.film r }

namespace Safe

variable {e} {D : Daylight S} (ok : e.Safe D)
include ok

lemma thin_sky (f) (sub : r.pair.face ⊆ f) :
    (e.film r).Sky D (⟨pure ()⟩ : UFrame Unit) f (fun _ => s.t g) (s.t g) :=
  have h := ok.sky _ le_rfl
  have fit := ok.slate.fit ok.cusp f
  { h with
    pair := r.good ok.slate
    sub, fit
    climate := fit.legal.climate (.of_forall fun _ => rfl)
    fits := .of_forall fun _ => fit
    mild := fun _ hi => h.mild _ (r.region hi) }

end Safe
end Event


section

variable (s) (g : Rise l Unit)

private def swatch (f : Face) : (f → ℚ) →ₗ[ℚ] (S.clock.Pigment → ℝ) where
  toFun x := (s.t g).sched.paint f (fun i => x i)
  map_add' x y := by rw [← map_add]; congr; ext; simp
  map_smul' a x := by
    simp only [RingHom.id_apply]
    rw [← map_rat_smul]
    congr; ext; simp [Rat.smul_def]

private lemma swatch_eq {f : Face} (x : f → ℚ) :
    swatch s g f x = ∑ i, (x i : ℝ) • S.clock.ink false (s.X i) := rfl

private lemma swatch_one {f : Face} (i : f) :
    swatch s g f (Pi.single i 1) = S.clock.ink false (s.X i) := by
  rw [swatch_eq, Fintype.sum_eq_single i]
  · simp
  · intro j ne; simp [Pi.single_eq_of_ne ne]

private lemma swatch_bleed {f : Face} (x : f → ℚ) :
    S.clock.stain false (S.clock.polar (fun i : f => s.X i) (fun i => x i)) = swatch s g f x := by
  have h : S.clock.bleed (swatch s g f x) = S.clock.polar (fun i : f => s.X i) (fun i => x i) :=
    S.clock.bleed_tint (fun _ => false) _ _
  rw [← h, swatch_eq]
  simp only [map_sum, map_smul, ClockData.bleed_ink]
  rfl

end

lemma Polished.counterpart (h : Polished s (g.y ()) p)
    {G : Face} {k j} (sub : G ⊆ s.G k) (c : G)
    (pitch : S.clock.Pitch (fun d : s.G j => s.X d) (s.X c))
    (x : G → ℚ) (hx : 0 ≤ x) (pin : 0 < x c) :
    ∃ y : s.G j → ℚ, (∀ i, 0 < y i) ∧
      (s.t g).sched.paint G (fun i => x i) =
        (s.t g).sched.paint (s.G j) (fun i => y i) := by
  obtain ⟨w, wp, pay⟩ := pitch
  obtain ⟨e, col⟩ := h.twin k j
  let send (i : G) : s.G j → ℚ :=
    if i = c then w else Pi.single (e ⟨_, sub i.property⟩) 1
  have pos (i j) : 0 ≤ send i j := by
    unfold send
    split
    · exact (wp j).le
    · rw [Pi.single_apply]; split <;> simp
  have pays (i) : swatch s g (s.G j) (send i) = S.clock.ink false (s.X i) := by
    unfold send
    split
    · next eq =>
        subst i
        rw [← swatch_bleed, pay]
        rfl
    · rw [swatch_one, ← col]
  refine ⟨∑ i, x i • send i, fun j => ?_, ?_⟩
  · rw [Finset.sum_apply]
    refine Finset.sum_pos' (fun i _ => mul_nonneg (hx i) (pos i j)) ⟨c, Finset.mem_univ _, ?_⟩
    simpa [send] using mul_pos pin (wp j)
  change swatch s g _ x = swatch s g _ _
  rw [swatch_eq, map_sum]
  simp only [map_smul, pays, Rat.cast_smul_eq_qsmul]


lemma Ribbon.counterpart (r : Ribbon s) (h : Polished s (g.y ()) p)
    (x : r.G → ℚ) (hx : 0 ≤ x) (pin : 0 < x r.hub) :
    ∃ y : s.G 1 → ℚ, (∀ i, 0 < y i) ∧
      (s.t g).sched.paint r.G (fun i => x i) =
        (s.t g).sched.paint (s.G 1) (fun i => y i) := by
  refine h.counterpart r.sub r.hub ?_ x hx pin
  simpa only [show s.X r.hub = s.z from h.color 0] using h.pitch 1


lemma paint_polar (s : Slate S) (g : Rise l Unit)
    {f : Face} (x : f → ℚ) :
    (s.t g).sched.paint f (fun i => x i) =
      S.clock.stain false (S.clock.polar (fun i : f => s.X i) (fun i => x i)) :=
  (swatch_bleed s g x).symm

lemma wrap_pos {f : Face} {x : f → ℚ} (pos : ∀ i, 0 < x i) :
    ∃ y : Col → ℚ, f.White y ∧ (∀ i ∈ f, 0 < y i) ∧ (fun i : f => (y i : ℝ)) =
      (fun i => (x i : ℝ)) := by
  let y (i) := if h : i ∈ f then x ⟨i, h⟩ else 0
  have good (i) (h : i ∈ f) : 0 < y i := by unfold y; rw [dite_eq_left h]; exact pos _
  refine ⟨y, ⟨fun _ h => dite_eq_right h, ?_, ?_⟩, good, ?_⟩
  · intro i
    simp only [Pi.zero_apply, y]
    split
    · exact (pos _).le
    · exact le_rfl
  · intro _ h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact ⟨_, good i hi⟩
  · ext i; simp [y, i.property]

lemma Event.Safe.drapes {D} {e : Event s g} (ok : e.Safe D) (r : Ribbon s) :
    Sponge.Rainbow (s.t g) (e.film r) := by
  have p (_i : r.G) : (0 : ℚ) < 1 := zero_lt_one
  obtain ⟨_, q, paint⟩ := r.counterpart ok.slate (fun _ => 1) (fun i => (p i).le) zero_lt_one
  obtain ⟨x, hx, xp, ex⟩ := wrap_pos (x := fun _ => 1) p
  obtain ⟨y, hy, yp, d⟩ := wrap_pos q
  rw [← d, ← ex] at paint
  exact ⟨x, y, hx, hy, xp, yp _ (e.film r).right.property, paint⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Slam
