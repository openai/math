module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wings
public import OAI.NumberTheory.Langlands.LatticeModifications.Flaps

import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# One-slot wing coordinates

* `Port`: a station with distinguished slot and fastest chip.
* Factorization of the rank unit in these coordinates.
* `land`: choosing a pose extending the fastest sample by offsets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed
open FieldSetup ArchGrid

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type*}

structure Port (r : Station I l y) (A : Badges) where
  i : I
  z : A.slots
  only : A.slots = {z.val}
  lead : A
  fastest : ∀ a ∈ A, a ≠ lead.val →
    (r.x a).speed (r.micro i a) < (r.x lead).speed (r.micro i lead)

variable {r : Station I l y} {A : Badges}

namespace Port

variable (t : Port r A)

lemma uniq (s : A.slots) : s = t.z :=
  Subtype.ext (Finset.mem_singleton.mp (Eq.mp
    (congrArg (s.val ∈ ·) t.only) s.property))

lemma slot (b : A) : b.val.slot = t.z.val :=
  congrArg Subtype.val (t.uniq ⟨_, Finset.mem_image_of_mem _ b.property⟩)

abbrev Rest := {a : A // a ≠ t.lead}

abbrev q := (r.v t.i).quake t.z
abbrev m := r.micro t.i
abbrev score := (r.s t.i).score
abbrev side (a : Badge) := (r.s t.i).side a.col
abbrev color (a : Badge) := (r.s t.i).color a.col

section
variable (Q : Gears) (P : Reserve)

abbrev fee (a : Badge) := (P.bits a).quota (t.m a) (t.score a)

def fac (a : Badge) := factor Q (r.x a) (t.m a) ((r.x a).side (t.m a))

lemma fac_pos (a : Badge) : 0 < t.fac Q a := factor_pos _ _ _ (Chip.side_pos ..)

abbrev spark := Q.seedDensity S.clock (t.color t.lead) (r.x t.lead) (t.m t.lead)

def wind := ∏ a : t.Rest, t.fac Q a.val

lemma wind_pos : 0 < t.wind Q := Finset.prod_pos fun _ _ => t.fac_pos ..

lemma quota_pos : 0 < r.quota P A t.i := by unfold Station.quota; positivity

lemma quota_eq : r.quota P A t.i =
    t.fee P t.lead * ∏ a : t.Rest, t.fee P a.val :=
  Fintype.prod_eq_mul_prod_subtype_ne (fun a : A => t.fee P a.val) t.lead

private lemma one_boost :
    Q.boost S.clock.totalDim ((r.s t.i).ratio t.lead) (r.x t.lead) (t.m t.lead) *
        t.fac Q t.lead = (r.s t.i).vol A * t.spark Q := by
  rw [Gears.boost, Schedule.ratio, t.slot, fac, factor_side, Schedule.vol]
  have ev : (∏ a ∈ A.slots, S.clock.vol ((r.s t.i).reference a)) =
      S.clock.vol ((r.s t.i).reference t.z) :=
    by
      rw (occs := .pos [1]) [t.only]
      rw [Finset.prod_singleton]
  rw [ev]
  unfold spark color Gears.seedDensity
  field_simp

private lemma block :
    A.unit Q (r.s t.i) r.x t.m =
      A.mass t.m * ((r.s t.i).vol A * t.spark Q * t.wind Q) := by
  have ea : A.atSlot t.z.val = A := by
    ext b
    rw [Badges.mem_atSlot, and_iff_left_iff_imp]
    intro hb
    exact t.slot ⟨_,hb⟩
  have ef : ∏ b ∈ A, Q.cost (r.x b) (t.m b) =
      A.mass t.m * (t.fac Q t.lead * t.wind Q) := by
    simp_rw [← factor_cost]
    rw [Finset.prod_mul_distrib, Badges.mass]
    congr 1
    exact (Finset.prod_attach A (t.fac Q)).symm.trans
      (Fintype.prod_eq_mul_prod_subtype_ne (fun a : A => t.fac Q a.val) t.lead)
  rw [Badges.unit, t.only, Finset.prod_singleton, ea,
    Q.unit_eq _ _ _ _ t.lead.property t.fastest, ef, ← t.one_boost]
  ring

lemma unit_sigma :
    P.unit A Q (r.s t.i) r.x t.m * (r.s t.i).sigma A =
      r.quota P A t.i * (t.spark Q * t.wind Q) := by
  rw [Station.quota_eq, Reserve.unit, block, Schedule.sigma]
  change _ = P.mass A t.m * _ * _
  field_simp

end

section

abbrev Route := t.Rest → Offset S.n F

def land (x : t.q.Pair) (e : t.Route) : r.poses A t.i where
  pair s := (t.uniq s).symm ▸ x
  offset b :=
    if h : b ∈ A then
      if h' : (⟨b,h⟩ : A) ≠ t.lead then e ⟨_, h'⟩
      else 1
    else 1

section

variable (x : t.q.Pair) (e : t.Route)

lemma pair : (t.land x e).pair t.z = x := rfl

lemma offset (a : t.Rest) : (t.land x e).offset a.val = e a := by
  unfold land
  dsimp only
  rw [dite_eq_left a.val.property, dite_eq_left a.property]

lemma zero : (t.land x e).offset t.lead = 1 := by simp [land, t.lead.property]

lemma joints (a : A) :
    r.joints A t.i (t.land x e) a =
      ((x.site (t.side a)).offset ((t.land x e).offset a)).songs (t.color a) (t.m a) := by
  have eq (z : A.slots) :
      ((((t.land x e).pair z).site (t.side a)).offset
        ((t.land x e).offset a)).songs (t.color a) (t.m a) =
      ((x.site (t.side a)).offset ((t.land x e).offset a)).songs (t.color a) (t.m a) := by
    rw [t.uniq z, pair]
  exact eq ⟨_,Finset.mem_image_of_mem _ a.property⟩

lemma active :
    r.joints A t.i (t.land x e) t.lead =
      (x.site (t.side t.lead)).songs (t.color t.lead) (t.m t.lead) := by
  rw [joints, zero, FieldSetup.Scope.Quake.Site.offset_one]

lemma inside (ok : S.OkLie)
    (he : ∀ a, e a ∈ (S.chartAt (r.x a.val).style).cube ((r.x a.val).side (t.m a.val))) :
    (t.land x e).Inside r.x t.m A := by
  suffices ∀ b : A, (t.land x e).offset b ∈ (S.chartAt (r.x b).style).cube ((r.x b).side (t.m b))
    from fun b hb => this ⟨b,hb⟩
  intro b
  by_cases h : b = t.lead
  · rw [h, zero]
    exact (ok.chartAt_ok _).toLocal.one_mem (by positivity)
  · have := he ⟨b,h⟩
    rw [← offset t x e] at this
    exact this

lemma tier {n} (hx : x.Tier n) : (t.land x e).Tier n := by
  intro z
  rw [t.uniq z, pair]
  exact hx

end
end
end Port
end OAI.NumberTheory.Langlands.LatticeModifications.Seed
