module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Map
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Transmission

import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Nominal

/-!
# Schedules and fares on the packing routes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Logic.Langlands.Pulse Real Stage

namespace Session

open Analysis.Langlands


variable [Scope] [Clock] [Scene] [Site]
open Scene Site

/-- Ferry between cells. -/
abbrev boat [Tick] (d : Level) (i j : Row) (p : Nat.Primes) :
    Cross L (lo i) (hi d j) := ⟨p⟩

variable (d : Level) (i j : ∀ [Tick], Row) {p : ∀ [Tick], Nat.Primes}

lemma legal : Often (∀ p ∈ atlas, (boat d i j p).lane.Legal L.toMill) :=
  (world.valid.and valid_atlas).imp fun ⟨w,g⟩ p h =>
    ⟨rfl,rfl,⟨w.good p (g _ h).1,Nat.zero_lt_one⟩,rfl⟩

lemma Route.opens (r : Route p) : Cross.Open (boat d i j p) :=
  ⟨world.works,(lo_ok _).bench _, (hi_ok ..).bench _,
    ((legal d i j).and r).imp fun ⟨g,h⟩ => g _ h⟩

lemma Station.full (s : Station p) : Cross.Full (boat d i i p) := by
  have r := s.route.opens d i i
  refine ⟨r.works,r.b,r.c,(r.legal.and s.active).imp fun ⟨g,h⟩ =>
    ⟨g, show L.K.frob p ^ 1 ∈ _ by rwa [pow_one]⟩,?_⟩
  have h : Often (|Band.gap .low (lo i) (hi d i) - delay (shot .low p)| ≤ (grep fuel)⁻¹) := by
    unfold Station at s
    pulse [narrow,s] with h s
    have g : Band.gap .low (lo i) (hi d i) = G := by
      simp [Band.gap, lo, hi, Band.cell, ground, altitude]
    rw [g,delay_shot]
    exact h _ s
  change Negligible rate (glim (|Band.gap .low (lo i) (hi d i) - delay (shot .low p)| / (lo i).w))
  pace [credit,rich,flush,h,(lo_ok i).width]

-- Prime weight ω has one power of log. Main high mass = exp G / √T,
-- so nominal cost per shot (even before width boost) enormous for low.
private lemma Route.z (r : Route p) : Often (|log p.val - G| ≤ 2) := r.zone

omit [Site] in
private lemma factor : Often (1 ≤ L.D.factor) := .pure L.D.ge

omit [Site] in
private lemma small_w : Often (0 < (lo i).w ∧ (lo i).w ≤ 1/10) :=
  (lo_ok i).good.imp fun h => ⟨h.wp,h.ws⟩

lemma Route.rich (r : Route p) :
    Negligible fuel (glim ((boat .main i j p).lane.den L.toMill)⁻¹) := by
  change Negligible fuel (glim (L.D.factor * 1 * (exp G / √T) *
    (log p.val / exp (delay (shot .low p))) / (lo i).w)⁻¹)
  simp only [delay_shot]
  pace [factor,ft,center,small_w i,r.z]

omit [Site] [Scene] in
lemma lo_vol : Limited (glim ((lo i).vol .low)) := by
  change Limited (glim (1 * (exp (lo i).t * 1)))
  pace [lo_t i]

lemma Route.out (r : Route p) : Cross.Out (boat .main i j p) := by
  refine ⟨r.opens ..,?_⟩
  change Negligible fuel (glim ((lo i).vol .low / _))
  pace [lo_vol i,r.rich i j]

-- Auxiliary high mass = √T; rich direction reverses.
lemma Route.back (r : Route p) : Cross.Back (boat .aux i j p) := by
  refine ⟨(r.opens ..).flip,?_⟩
  change Negligible fuel (glim ((√T * (exp (-(hi .aux j).t) * √T)) /
    (L.D.factor * √T * 1 * (log p.val / exp (delay (shot .high p))) / (lo i).w)))
  simp only [delay_shot]
  pace [factor,ft,center,small_w i,r.z,hi_t .aux j]

-- Return across a scheduled route takes a negligible fraction of
-- the tank. The low layout permits all rows except its own in apart.
abbrev ListLow [Tick] (A : Alphabet) :=
  ∀ b, (L.slot .low b).Flag A

def recipe [Tick] {A : Alphabet} (x : ListLow A) : Recipe L.toMill A :=
  ground.layout L.toMill .low Unit fun b _ => x b

variable {A : ∀ [Tick], Alphabet} (x : ∀ [Tick], ListLow A)

omit [Site] in
lemma tank : Limited (glim ((recipe x).tank (lo i))) := by
  have c : Often (0 ≤ (recipe x).crest ∧ (recipe x).crest ≤ exp 1) := by
    pulse [bound_lo] with h
    change 0 ≤ (recipe x).crest ∧ (recipe x).crest ≤ _
    unfold Recipe.crest
    generalize_proofs ne
    obtain ⟨j,_,e⟩ := Finset.exists_mem_eq_sup' ne
      (fun j : (recipe x).row => ((recipe x).band j).other (recipe x).side)
    rw [e]
    change 0 ≤ exp (lo j).t * 1 ∧ exp (lo j).t * 1 ≤ _
    rw [mul_one]
    exact ⟨(exp_pos _).le, exp_le_exp.mpr (abs_le.mp (h _)).2⟩
  change Limited (glim ((1+1) * (exp (lo i).t * 1 + (recipe x).crest)))
  pace [c,lo_t i]

lemma Route.stop (r : Route p) : Cross.Stop (boat .main i j p) (recipe x) := by
  refine ⟨rfl,ground_window.good.imp fun g => ⟨i,fun _ h => g.disjoint h⟩,?_,?_⟩
  · have h : Often (0 + 1/20 ≤ (hi .main j).t) := by pace [center_big,hi_t .main j]
    exact (ground_window.good.and h).imp fun ⟨g,h⟩ a =>
      Set.Ioc_disjoint_Ioc_of_le ((g.within a).right.trans h)
  · change Negligible fuel (glim ((recipe x).tank (lo i) / _))
    pace [r.rich i j,tank i x]

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
