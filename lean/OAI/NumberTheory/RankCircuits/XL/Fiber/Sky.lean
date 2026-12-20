module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Seat

/-!
# The family of cuts

Our model will be described entirely in terms of subrings obtained by
intersecting the function field on the page with a number of valuation
rings, horizontal or vertical or (most interesting) both. Here we set
up the family of cuts; see also Silk (`Cuts`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

/-- All the cuts. -/
def sky (q : Primes) : Set (AV X) :=
  Set.range (@Seat.w q) ∪ Set.range (@Sail.w q)

lemma Seat.cut (r : Seat q) : r.w ∈ sky q := .inl ⟨r,rfl⟩
lemma Sail.cut (s : Sail q) : s.w ∈ sky q := .inr ⟨s,rfl⟩

variable [FiberAPI]

lemma sky_na {w} (h : w ∈ sky q) : IsNonarchimedean w := by
  rcases h with ⟨r,rfl⟩ | ⟨s,rfl⟩
  · exact r.na
  exact s.na

lemma sky_const {w} (h : w ∈ sky q) (A : Terrace q) {x} (hx : x ∈ A.O) : w x ≤ 1 := by
  rcases h with ⟨r,rfl⟩ | ⟨s,rfl⟩
  · exact r.bound (r.O A hx)
  exact s.bound hx

lemma sky_slide {w} (h : w ∈ sky q) {a} (g : a ∈ harbor q) : slide a w ∈ sky q := by
  rcases h with ⟨r,rfl⟩ | ⟨s,rfl⟩
  · exact (r.push a).cut
  exact (s.push g).cut

/-- The cuts incident to R. -/
def beams (q) (R : Span X) := {w ∈ sky q | R ≤ disk w}

namespace Page

variable (A : Page q)
variable {U : Set (AV X)} {R : Span X} {x : X}

lemma finite_poles (hu : U ⊆ sky q) (x) :
    (cutBall A.F '' poles U x).Finite := by
  by_cases n : x = 0
  · simp [poles,n, not_lt.mpr (zero_le_one : (0:ℝ) ≤ 1)]
  have h := finite_via (g := cutBall A.F)
    (Passive.finite_support n (NeZero.pos A.M)) (by
      intro v _ w _ e
      refine twins_iff.mpr fun y hy => ?_
      have : y ∈ closedUnit (full A.M) v ↔ y ∈ closedUnit (full A.M) w := by rw [e]
      simpa only [closedUnit,Set.mem_ofPred_eq,and_iff_right (A.level hy)] using this)
  refine (h.union A.finite_vertical).subset ?_
  rintro _ ⟨w,⟨uw,p⟩,rfl⟩
  rcases hu uw with ⟨r,rfl⟩ | v
  · exact .inl ⟨_,⟨r.place,p.ne'⟩,rfl⟩
  exact .inr ⟨_,v,rfl⟩

/-- Rings of our general form. -/
def rim (A : Page q) (U : Set (AV X)) :=
  stopDelta (A.F ⊓ ⨅ w ∈ U, disk w)

lemma mem_rim (hu : U ⊆ sky q) :
    x ∈ A.rim U ↔ x ∈ A.F ∧ ∀ w ∈ U, w x ≤ 1 := by
  rw [rim,stopDelta_eq,Span.mem_inf]
  simp only [Span.mem_iInf]
  exact and_congr Iff.rfl (forall_congr' fun _ =>
    forall_congr' fun h => mem_disk (sky_na (hu h)))

lemma rim_le (hu : U ⊆ sky q) : A.rim U ≤ A.F := fun _ h => ((A.mem_rim hu).mp h).1

lemma box_rim (hu : U ⊆ sky q) : Box (A.rim U) :=
  ⟨Span.one_le.mpr ((A.mem_rim hu).mpr ⟨A.safe.box.one_mem,fun _ _ => by mist only⟩),
    Span.mul_le.mpr (by
      simp only [A.mem_rim hu]
      rintro x y ⟨xf,hx⟩ ⟨yf,hy⟩
      exact ⟨A.safe.box.mul_mem xf yf,fun _ h => by mist only [hx _ h,hy _ h]⟩)⟩

lemma bound_rim (hu : U ⊆ sky q) {w} (h : w ∈ U) (hx : x ∈ A.rim U) :
    w x ≤ 1 := ((A.mem_rim hu).mp hx).2 w h

lemma constants_rim (hu : U ⊆ sky q) : A.O ≤ A.rim U :=
  fun _ h => (A.mem_rim hu).mpr ⟨A.O_le h,fun _ w => sky_const (hu w) A.toTerrace h⟩

/-- Clear poles with control over the denominator. -/
lemma clear (hu : U ⊆ sky q) (hx : x ∈ A.F)
    (P : X → Prop) (one : P 1) (mul : ∀ ⦃y z⦄, P y → P z → P (y*z))
    (h : ∀ w ∈ U, 1 < w x → ∃ d ∈ A.rim U, P d ∧ w d < 1) :
    ∃ d ∈ A.rim U, P d ∧ d*x ∈ A.rim U := by
  classical
  have b := A.box_rim hu
  have step (t : Finset (AV X)) (ht : ∀ w ∈ t, w ∈ poles U x) :
      ∃ d ∈ A.rim U, P d ∧ ∀ w ∈ t, w (d*x) ≤ 1 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨_,b.one_mem,one,by simp⟩
    | @insert w t _ ih =>
      rw [Finset.forall_mem_insert] at ht
      obtain ⟨d,hd,pd,e⟩ := ih ht.2
      obtain ⟨u,p⟩ := ht.1
      obtain ⟨y,hy,py,s⟩ := h w u p
      have pp (n : ℕ) : P (y ^ n) := by
        induction n with
        | zero => simpa
        | succ n ih => rw [pow_succ]; exact mul ih py
      obtain ⟨n,a⟩ := exists_pow_lt_of_lt_one (show 0 < (w x)⁻¹ by mist only [p]) s
      refine ⟨_,b.mul_mem (b.pow_mem hy n) hd,mul (pp n) pd, ?_⟩
      rw [Finset.forall_mem_insert]
      exact ⟨by mist only [p,a,A.bound_rim hu u hd],fun _ m => by
        mist only [e _ m,A.bound_rim hu (ht.2 _ m).1 (b.pow_mem hy n)]⟩
  obtain ⟨t,m,g,_⟩ := samples (A.finite_poles hu x)
  obtain ⟨d,hd,pd,e⟩ := step t (fun _ h => m h)
  have f := A.safe.box.mul_mem (A.rim_le hu hd) hx
  refine ⟨d,hd,pd,(A.mem_rim hu).mpr ⟨f,fun w u => ?_⟩⟩
  by_cases p : 1 < w x
  · obtain ⟨_,mt,k⟩ := g (mem_poles.mpr ⟨u,p⟩)
    exact (cutBall_le k f).mpr (e _ mt)
  mist only [p,A.bound_rim hu u hd]

lemma cuts_rim (hu : U ⊆ sky q)
    (live : ∀ w ∈ U, ∃ x ∈ A.rim U, x ≠ 0 ∧ w x < 1) :
    Cuts U A.F (A.rim U) where
  safe := A.safe
  ultra _ h := sky_na (hu h)
  finite x _ := A.finite_poles hu x
  mem := A.mem_rim hu
  field := by
    have b := A.box_rim hu
    exact le_antisymm ((b.frac_le A.safe).mpr (A.rim_le hu))
      (fun _ h => b.mem_frac.mpr
        (A.clear hu h (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) (fun w u _ => live w u)))

lemma cuts_beams (hu : U ⊆ sky q) (h : Cuts U A.F R) :
    Cuts (beams q R) A.F R where
  safe := A.safe
  field := h.field
  ultra _ b := sky_na b.1
  finite x _ := A.finite_poles (fun _ b => b.1) x
  mem := ⟨fun g => ⟨h.le g,fun _ b => (mem_disk (sky_na b.1)).mp (b.2 g)⟩,
    fun ⟨f,j⟩ => h.mem.mpr ⟨f,fun _ u => j _ ⟨hu u,h.le_disk u⟩⟩⟩

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
