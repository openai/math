module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Actual
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Stamp


/-!
# Allocating slots on a common gate
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Lab EN Bays

variable {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes} {t : Tuner}
variable {m : Micro} {B s : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c} {w : Stock m} {R : Reel c}


/-- An experiment with full stock, without restrictions. -/
structure Day (A : RateAtlas K) (t : Tuner) (h : Chassis c) (w : Stock m) where
  prime : Nat.Primes
  geo : Geo K
  choir : Choir A geo prime
  song : w.Songs h prime

/-- Physical raw slot label. -/
def seat (A : RateAtlas K) (h : Chassis c) (m : Micro) (R : Reel c) (j : R.Slot) :=
  A (R.rate j.1) (m.equip (R.Ax h j.1))

namespace Day

variable (s₀ : Day A t h w)

abbrev vibe (l : w.Leaf) := s₀.choir.vibe t (s₀.song l)

def leaf (l : w.Leaf) : Echo s₀.geo (w.leafLab A h l) :=
  ((s₀.vibe l).voltage (w.chip l)).scale (workerClock m)⁻¹

abbrev actual : Echo s₀.geo (w.lab A h) := signal _ (s₀.leaf)

def rider (k : Hire w R) (j : R.Slot) : Echo s₀.geo (seat A h m R j) :=
  ((s₀.vibe (k.leaf j)).row (k.row j)).take _

abbrev bus (k : Hire w R) := signal _ (s₀.rider k)

end Day

/-- Unload the bus; the remainder is another beam. -/
structure Spool (A : RateAtlas K) (t : Tuner) (h : Chassis c) (k : Hire w R) where
  passive : Lab K
  gate : Gate (w.lab A h) ((pack (seat A h m R)).prod passive)
  idle (a : Day A t h w) : Echo a.geo passive
  exact (a : Day A t h w) :
    a.actual.push gate = (a.bus k).tens (idle a)

lemma echo_ext {G : Geo K} {L : Lab K} {x y : Echo G L} (h : ∀ t, x.point t = y.point t) :
    x = y := by
  have e : x.variance = y.variance := by rw [x.variance_eq,y.variance_eq,h]
  cases x; cases y; congr; exact funext h

namespace Spool

variable (Ω : Type*) (d : Ω → Day A t h w) (u : Ω → ℝ)

private abbrev base := fun i => (d i).geo

private abbrev fares (l : w.Leaf) (r : c.WorkerRow m) : PosReal :=
  h.rate (w.chip l) m (some (w.worker l)) r

private abbrev load (l : w.Leaf) (r : c.WorkerRow m) :=
  stamp (g:=base Ω d) (fun i => (((d i).vibe l).row r).point (u i))

private lemma leaf_load (l : w.Leaf) :
    (∏ r, load Ω d u l r (fares (h:=h) l r)) ∣
      mark (base Ω d) (w.leafLab A h l) (fun i => ((d i).leaf l).point (u i)) := by
  simp only [Day.leaf,RayBeam.scale,Vibe.voltage_point,Vibe.leaf_point,
    abs_of_pos (show 0 < (workerClock m)⁻¹ by positivity)]
  unfold Stock.leafLab Chassis.leafLab
  rw [mark_tens,mark_tensPi]
  have tim (z : ℝ) : m.workerAmp * (m.M ^ 2 * ((workerClock m)⁻¹ * z)) = z := by
    unfold workerClock
    field_simp
  simp only [Vibe.rowBeam_point, Chip.leafAmp,tim]
  exact dvd_mul_left _ _

private lemma ratio (k : Hire w R) (hk : k.Fits) :
    mark (base Ω d) _ (fun i => ((d i).bus k).point (u i)) ∣
      mark (base Ω d) _ (fun i => (d i).actual.point (u i)) := by
  classical
  have h := spend_across (fun j => (k.leaf j,k.row j)) (fun j => R.rate j.1)
    (fun (l,r) => fares (h:=h) l r)
    (fun (l,r) => load Ω d u l r)
    (by rintro ⟨_,_⟩; exact stamp_add _)
    (by
      rintro ⟨l,r⟩
      simp only [Prod.mk.injEq]
      exact hk l r)
  rw [Fintype.prod_prod_type] at h
  simp only [Day.bus, Day.actual,signal,RayBeam.pi,Stock.lab]
  rw [mark_tensPi,mark_tensPi]
  exact h.trans (Finset.prod_dvd_prod_of_dvd _ _ (fun l _ => leaf_load Ω d u l))

private lemma supplement {G : Geo K} {L N : Lab K} (x : Echo G (L.prod N))
    (y : Echo G L) (z : ℝ → State G N)
    (h : ∀ t, x.point t = y.point t ⊗ₑ z t) :
    ∃ w : Echo G N, x = y.tens w := by
  refine ⟨⟨z,x.variance-y.variance,?_,?_⟩,echo_ext h⟩
  · apply dist_eq_zero.mp
    rw [← dist_tens_tens_left (0 : State G L),zero_tens_zero]
    conv_lhs => lhs; rw [← y.start,← h]
    simp [x.start]
  · intro s t hs ht
    have a := x.ray hs ht
    rw [h,h,dist_tens_sq,y.ray hs ht] at a
    rw [mul_sub,← a,add_sub_cancel_left]

lemma exists_spool (A : RateAtlas K) (t : Tuner) (h : Chassis c)
    (k : Hire w R) (hk : k.Fits) : Nonempty (Spool A t h k) := by
  obtain ⟨s,e⟩ := ratio (Day A t h w × ℝ) Prod.fst Prod.snd k hk
  obtain ⟨L,z,rfl⟩ := exists_mark s
  obtain ⟨g,hg⟩ := mark_eq.mp (e.trans (mark_tens _ _).symm)
  choose w hw using fun a : Day A t h w =>
    supplement (a.actual.push g) (a.bus k) (fun t => z (a,t)) (fun t => hg (a,t))
  exact ⟨L,g,w,hw⟩

end Spool
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
