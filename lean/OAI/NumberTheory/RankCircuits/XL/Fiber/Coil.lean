module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Watt

/-!
# The Spin calculations

Compute the action on the leading terms of the two eigen-coordinates
at a depth-one knot. Together with the calculation on the constant
uniformizer, this verifies the action hypotheses for Mic at inertia
paired with the rotor, and also at wild inertia with the pure
coefficient action.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Rotor

abbrev coil := MulSemiringAction.toRingEquiv CX X

namespace Page.Point.Knot

variable [FiberAPI] {A : Page q} {x : A.Point} (k : x.Knot)
variable {d : ℕ} (r : A.Ripe d) {P : CX}

include k r

lemma rotate_voltage (h : Verse P (tau q) (rotor q)) :
    P • A.posX - alpha q * A.posX ∈ x.m * x.volt d ∧
    P • A.posY - beta q * A.posY ∈ x.m * x.volt d := by
  have e := h.peg A e₁
  rw [rotor_e,A.peg1,A.peg2,smul_sub] at e
  have a : P • A.posX - alpha q * A.posX = P • A.posY - beta q * A.posY := by
    linear_combination e
  have t := k.linear_rib r.depth d 2
  rw [Page.rib,pow_two,act_mul,rotor_e,← h.peg,A.peg2,smul_sub,smul_mul',smul_mul',
    h.alpha_fixed,h.beta_fixed] at t
  have z : (alpha q - beta q) * (P • A.posX - alpha q * A.posX) ∈ x.m * x.volt d := by
    convert t using 1
    linear_combination -(beta q)*a
  silk [x.volt_kit d,hub x]

variable {τ : GLoc q}

omit k in
lemma rotate_wild (h : Verse P τ (mirror q τ)) (w : τ ∈ wild q) :
    P • A.posX = A.posX ∧ P • A.posY = A.posY := by
  have e : Rotor.read q (cycl q (North.loc q τ)) = 1 := by
    rw [read_eq,← cycl₁_val,cycl₁_wild q w]
    simp
  have p (T) : P • A.peg T = A.peg T := by
    rw [h.peg]
    apply peg_read r.depth <;> simp [act,mirror,e]
  simp only [posY,posX,puff_div,smul_sub,smul_mul',p,h.alpha_fixed,h.beta_fixed,and_self]

omit r in
private lemma spin_core {g : Kq q} (h : Verse P τ g) {c η : X} (m : η ∈ x.R)
    (z : A.twirl τ ^ d - c ∈ x.m)
    (a : P • A.posX - c * A.posX ∈ x.m * x.volt d)
    (b : P • A.posY - η * c * A.posY ∈ x.m * x.volt d) :
    Spin x.R x.m A.posX A.posY A.z d (coil P) (A.twirl τ) η where
  unit := twirl_unit x h.inert
  inertia _ a := h.echo k a
  onZ := by
    change P • A.z - _ ∈ _
    rw [A.twirl_action h,sub_self]; exact zero_mem _
  onX := by
    change P • A.posX - _ ∈ x.m * x.volt d
    rw [← sub_add_sub_cancel _ (c * A.posX), ← sub_mul]
    silk [x.volt_kit d]
  onY := by
    change P • A.posY - _ ∈ x.m * x.volt d
    rw [← sub_add_sub_cancel _ (η * c * A.posY), ← sub_mul, ← mul_sub]
    silk [x.volt_kit d]

lemma spin_rotor (h : Verse P (tau q) (rotor q)) :
    Spin x.R x.m A.posX A.posY A.z d (coil P) (A.twirl (tau q)) (glimmer q) := by
  obtain ⟨a,b⟩ := k.rotate_voltage r h
  exact spin_core k h (spoke x).unit.mem (r.twirl x) a (by rwa [glimmer_mul])

lemma spin_wild (h : Verse P τ (mirror q τ)) (w : τ ∈ wild q) :
    Spin x.R x.m A.posX A.posY A.z d (coil P) (A.twirl τ) 1 := by
  obtain ⟨a,b⟩ := rotate_wild r h w
  exact spin_core k h x.ring.box.one_mem (twirl_wild x h.inert w d)
    (by simp [a]) (by simp [b])

end Page.Point.Knot

/-! ## Application of Mic to mild representatives -/

namespace Page

variable [FiberAPI] [MicAPI X] {A : Page q} {d : ℕ} (r : A.Ripe d)
variable {n : ℕ} (c : Cool q n) {f : X}

include r c

lemma Ripe.wild_cover {P τ} (h : Verse P τ (mirror q τ)) (w : τ ∈ wild q)
    (m : A.Mild n f) :
    A.Cover n (P • f / f) := by
  have s := m.smul h.mem (h.keeps A)
  refine (s.div m).cover c.pos (fun x k => ?_)
  exact MicAPI.scalar x.sheet (k.petal r) (k.spin_wild r h w)
    ⟨_,spoke x⟩ (by silk [x.ring,x.fine.nat_unit c]) (m.cut x) (s.cut x)

lemma Ripe.rotor_cover {P} (h : Verse P (tau q) (rotor q)) (m : A.Mild n f) :
    A.Cover n (∏ i ∈ Finset.range (q.val+1), P ^ i • f) := by
  have u (i : ℕ) : A.Mild n (P ^ i • f) := by
    induction i with
    | zero => rwa [pow_zero,one_smul]
    | succ i ih =>
      rw [pow_succ',mul_smul]
      exact ih.smul h.mem (h.keeps A)
  have a (l : ℕ) : A.Mild n (∏ i ∈ Finset.range l, P ^ i • f) := by
    induction l with
    | zero => simpa using (Mild.one (A := A) (n := n))
    | succ l ih =>
      rw [Finset.prod_range_succ]
      exact ih.mul (u _)
  have e (i : ℕ) : P ^ i • f = (coil P ^ i) f := by rw [← map_pow]; rfl
  refine (a _).cover c.pos (fun x k => ?_)
  simp_rw [e]
  exact MicAPI.norm x.sheet (k.petal r) (k.spin_rotor r h)
    (spoke x) (by silk [x.ring,x.fine.nat_unit c]) (fun i => by rw [← e]; exact (u i).cut x)

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
