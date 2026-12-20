module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Sail
public import OAI.NumberTheory.RankCircuits.XL.Silk.Krull

/-!
# Horizontal places and specialization

A seat will also give us a point of the special fiber, simply by evaluating
horizontal-residue constants in the chosen field with valuation, and then
reducing. Here we note two basic criteria concerning the resulting
refined valuation ring: integrality in a finite extension; and a
specialization test for local rings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

@[ext] structure Seat (_q : Primes) where
  w : AV X
  place : XPlace w

scoped instance (r : Seat q) : Mist.Ultra r.w := ⟨r.place.nonarch⟩

namespace Seat

variable (r : Seat q)

def push (a : CX) [FiberAPI] : Seat q where
  w := slide a r.w
  place := by
    have e : slide a r.w = ride r.w a⁻¹ := AbsoluteValue.ext fun _ => rfl
    rw [e]; exact r.place.ride _

lemma na : IsNonarchimedean r.w := r.place.nonarch

lemma const_le (c) : r.w (constX c) ≤ 1 := by
  by_cases h : c = 0
  · simp [h]
  exact (r.place.trivial _ h).le

lemma const_eq {c} (h : r.w (constX c) < 1) : c = 0 :=
  by_contra fun e => h.ne (r.place.trivial _ e)

lemma z (A : Terrace q) : r.w A.z = 1 :=
  r.place.trivial _ A.uniform.2.1

/-- Refined valuation ring. -/
def D := stopDelta <| hull {x | ∃ c, v q c ≤ 1 ∧ r.w (x - constX c) < 1}

def P := stopDelta <| hull {x | ∃ c, v q c < 1 ∧ r.w (x - constX c) < 1}

variable {x y : X} {b c : ℂ}

lemma mem_D : x ∈ r.D ↔ ∃ c, v q c ≤ 1 ∧ r.w (x - constX c) < 1 := by
  rw [D,stopDelta_eq]
  refine ⟨hull_induction ⟨0,by simp⟩ ?_ (fun _ h => h), fun h => mem_hull h⟩
  rintro x y ⟨b,bv,bw⟩ ⟨c,cv,cw⟩
  exact ⟨b-c, by mist only [bv,cv], by rw [map_sub constX,sub_sub_sub_comm]; mist only [bw,cw]⟩

lemma mem_P : x ∈ r.P ↔ ∃ c, v q c < 1 ∧ r.w (x - constX c) < 1 := by
  rw [P,stopDelta_eq]
  refine ⟨hull_induction ⟨0,by simp⟩ ?_ (fun _ h => h), fun h => mem_hull h⟩
  rintro x y ⟨b,bv,bw⟩ ⟨c,cv,cw⟩
  exact ⟨b-c, by mist only [bv,cv], by rw [map_sub constX,sub_sub_sub_comm]; mist only [bw,cw]⟩

lemma Dconst : constX c ∈ r.D ↔ v q c ≤ 1 :=
  r.mem_D.trans ⟨fun ⟨d,dv,dw⟩ => (sub_eq_zero.mp
    (r.const_eq ((map_sub constX c d).symm ▸ dw))) ▸ dv,
    fun e => ⟨_,e,by simp⟩⟩

lemma Pconst : constX c ∈ r.P ↔ v q c < 1 :=
  r.mem_P.trans ⟨fun ⟨d,dv,dw⟩ => (sub_eq_zero.mp
    (r.const_eq ((map_sub constX c d).symm ▸ dw))) ▸ dv,
    fun e => ⟨_,e,by simp⟩⟩

lemma core (h : r.w x < 1) : x ∈ r.P :=
  r.mem_P.mpr ⟨0,by simp [h]⟩

lemma bound (h : x ∈ r.D) : r.w x ≤ 1 := by
  obtain ⟨c,_,w⟩ := r.mem_D.mp h
  mist only [w,r.const_le c]

lemma mul_res (hx : r.w (x - constX b) < 1) (hy : r.w (y - constX c) < 1) :
    r.w (x*y - constX (b*c)) < 1 := by
  rw [map_mul, ← sub_add_sub_cancel (x*y) (constX b*y),← sub_mul,← mul_sub]
  mist only [hx,hy,r.const_le b,r.const_le c]

lemma inv_res (hx : r.w (x - constX b) < 1) (h : b ≠ 0) :
    r.w (x⁻¹ - constX b⁻¹) < 1 := by
  have nz : x ≠ 0 := by mist only [hx,r.place.trivial b h]
  rw [map_inv₀,inv_sub_inv nz ((map_ne_zero _).mpr h), ← neg_sub]
  mist only [hx,r.place.trivial b h]

lemma ring : Local r.D r.P where
  box := ⟨Span.one_le.mpr (by rw [← map_one constX,r.Dconst]; simp),
    Span.mul_le.mpr (by
      simp only [r.mem_D]
      rintro x y ⟨b,bv,bw⟩ ⟨c,cv,cw⟩
      exact ⟨b*c,by mist only [bv,cv],r.mul_res bw cw⟩)⟩
  pocket := ⟨Span.mul_le.mpr (by
      simp only [r.mem_D,r.mem_P]
      rintro x y ⟨b,bv,bw⟩ ⟨c,cv,cw⟩
      exact ⟨b*c,by mist only [bv,cv],r.mul_res bw cw⟩),
    fun _ h => let ⟨_,s,w⟩ := r.mem_P.mp h; r.mem_D.mpr ⟨_,s.le,w⟩⟩
  proper := by rw [Span.one_le,← map_one constX,r.Pconst]; simp
  inv x h n := by
    obtain ⟨c,s,w⟩ := r.mem_D.mp h
    have u : 1 ≤ v q c := not_lt.mp fun e => n (r.mem_P.mpr ⟨_,e,w⟩)
    exact r.mem_D.mpr ⟨c⁻¹,by mist only [u],r.inv_res w (by mist +canonProp only [u])⟩

lemma unit_const : UnitAt r.D (constX c) ↔ v q c = 1 := by
  have i := r.Dconst (c := c)
  have p := r.Pconst (c := c)
  silk [r.ring,(show v q c = 1 ↔ v q c ≤ 1 ∧ ¬ v q c < 1 by mist only)]

lemma zP (A : Terrace q) : A.z ∈ r.P :=
  r.Pconst.mpr A.uniform.2.2.1

lemma residue (hx : x ∈ r.D) :
    ∃ c ∈ snow q, v q c ≤ 1 ∧ x - constX c ∈ r.P := by
  obtain ⟨c,s,w⟩ := r.mem_D.mp hx
  obtain ⟨d,hd,t,e⟩ := rem_surj q (rem q c)
  have : constX c - constX d ∈ r.P := by
    rw [← map_sub,r.Pconst,← rem_eq_iff q s t,e]
  exact ⟨_,hd,t,by silk [r.core w]⟩

variable [FiberAPI]

lemma O (A : Terrace q) : A.O ≤ r.D := by
  intro x hx
  obtain ⟨xc,s⟩ := A.integers.mem.mp hx
  obtain ⟨_,_,rfl⟩ := A.mem_C.mp xc
  rw [r.Dconst, ← glow_const]
  exact s

lemma either (x : X) : x ∈ r.D ∨ x⁻¹ ∈ r.P := by
  by_cases h : r.w x ≤ 1
  · obtain ⟨c,w⟩ := Passive.residue r.place h
    by_cases s : v q c ≤ 1
    · exact .inl (r.mem_D.mpr ⟨_,s,w⟩)
    exact .inr (r.mem_P.mpr ⟨c⁻¹,by mist only [s],r.inv_res w (by mist +canonProp only [s])⟩)
  exact .inr (r.core (by mist only [h]))

lemma push_w (a) (x) : (r.push a).w x = r.w (a⁻¹ • x) := rfl

lemma push_inv_w (a) (x) : (r.push a⁻¹).w x = r.w (a • x) := by rw [push_w,inv_inv]

lemma push_D {a} (h : a ∈ harbor q) (hx : x ∈ r.D) : a • x ∈ (r.push a).D := by
  obtain ⟨c,s,w⟩ := r.mem_D.mp hx
  exact (r.push a).mem_D.mpr ⟨a.base c, by rwa [harbor_isometry h],
    by rwa [← smul_constX,← smul_sub,push_w,inv_smul_smul]⟩

lemma push_P {a} (h : a ∈ harbor q) (hx : x ∈ r.P) : a • x ∈ (r.push a).P := by
  obtain ⟨c,s,w⟩ := r.mem_P.mp hx
  exact (r.push a).mem_P.mpr ⟨a.base c, by rwa [harbor_isometry h],
    by rwa [← smul_constX,← smul_sub,push_w,inv_smul_smul]⟩

variable {R S M : Span X}

/-- Valuation criterion for a finite extension in X. -/
lemma finite (b : Box R) (h : R ≤ r.D) (c : Box S) (f : FG R S) :
    S ≤ r.D := by
  intro x hx
  by_contra n
  have i := (r.either x).resolve_left n
  have := r.ring.nak_zero (f.extend b r.ring.box h) (by silk [r.ring])
  silk [r.ring]

/-- Specialization: in a local ring containing the integers of a
terrace and horizontally bounded at this seat, the maximal ideal
maps into P. -/
lemma specialize (b : Local R M) {A : Terrace q} (h : A.O ≤ R)
    (hor : R ≤ disk r.w) : M ≤ r.P := by
  intro x hx
  have xw := (mem_disk r.na).mp (hor (b.pocket.le hx))
  obtain ⟨c,w⟩ := Passive.residue r.place xw
  refine r.mem_P.mpr ⟨c,?_,w⟩
  by_contra! n
  obtain ⟨T,t⟩ := Terrace.cover q (c⁻¹)
  obtain ⟨B,l,m⟩ := exists_ge_ge A T
  have hc := B.integral (Terrace.mono m t) (by mist only [n])
  have diff := r.mul_res (c := c⁻¹) (y := constX c⁻¹) w (by simp)
  rw [mul_inv_cancel₀ (by mist +canonProp only [n]),map_one] at diff
  have sm := (mem_core r.na).mpr diff
  have cut := local_disk r.na
  have bl := B.boxO
  have bound : B.O ≤ disk r.w := fun _ hi =>
    (mem_disk r.na).mpr (r.bound (r.O B hi))
  have f := (Terrace.finiteO l).extend A.boxO b.box h
  have one : 1 ≤ Silk.core r.w + M * (R * B.O) := by silk
  have := b.nak f (show Over R (Silk.core r.w) by silk) (by silk)
  silk

end Seat
end OAI.NumberTheory.RankCircuits.XL.Fiber
