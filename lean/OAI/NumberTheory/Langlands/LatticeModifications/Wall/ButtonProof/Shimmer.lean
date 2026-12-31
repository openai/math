module

import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof.Whole
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # Polynomial approximability at every depth -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
open Tags _root_.OAI.NumberTheory.Langlands.Witt

variable {G : Ground} {F : FieldOver G}
local notation "D" => F.osc.Frame
local notation "A" => F.osc.W
local notation "O" => F.osc.ball
local notation "ι" => algebraMap A D
local notation "J" => F.osc.depth
variable {I : Type}
local notation "Ω" => (I → O)
local notation "PL" => Laurent G.p (MvPolynomial I O)
open MvPolynomial

variable (F I) in
def shimmer : Subring (Ω → D) :=
  ⨅ t, let q := Ideal.Quotient.mk (J t)
       (RingHom.pi (fun z : Ω =>
         q.comp (Frame.of.comp (Laurent.map (eval z))))).range.comap
         (RingHom.pi fun z => q.comp (Pi.evalRingHom _ z))

variable (F)
lemma shimmer_iff (f : Ω → D) :
    f ∈ shimmer F I ↔
      ∀ t, ∃ y : PL, ∀ z, f z - Frame.of (Laurent.map (eval z) y) ∈ J t := by
  rw [shimmer, Subring.mem_iInf]
  refine forall_congr' fun t => ?_
  rw [Subring.mem_comap, RingHom.mem_range]
  exact exists_congr fun _ =>
    funext_iff.trans (forall_congr' fun _ => eq_comm.trans Ideal.Quotient.eq)

lemma shimmer_const (x : D) : (fun _ => x) ∈ shimmer F I := by
  rw [shimmer_iff]
  intro t
  obtain ⟨y,hy⟩ := Frame.approx x (t / Real.log G.p)
  refine ⟨Laurent.map C y, fun z => ?_⟩
  rw [← RingHom.comp_apply (Laurent.map _), ← Laurent.map_comp,
    show (eval z).comp C = RingHom.id O from RingHom.ext fun a => by simp, Laurent.map_id]
  exact hy

lemma shimmer_teich (i : I) :
    (fun z => ι (WittVector.teichmuller G.p (z i))) ∈ shimmer F I := by
  rw [shimmer_iff]
  intro t
  refine ⟨Laurent.teich G.p (X i), fun z => ?_⟩
  rw [Laurent.map_teich, eval_X]
  apply Ideal.Quotient.eq.mp
  rfl

lemma shimmer_frob (f : Ω → D) (hf : f ∈ shimmer F I) :
    (fun z => Frame.frob (f z)) ∈ shimmer F I := by
  rw [shimmer_iff] at *
  intro t
  obtain ⟨y,hy⟩ := hf (t / G.p)
  refine ⟨Laurent.map (frobenius _ G.p) y, fun z => ?_⟩
  have e : (eval z).comp (frobenius _ G.p) = (frobenius O G.p).comp (eval z) :=
    RingHom.ext fun x => map_pow (eval z) x G.p
  rw [← RingHom.comp_apply (Laurent.map _), ← Laurent.map_comp, e, Laurent.map_comp]
  change Frame.frob _ - Frame.of (Laurent.frob _) ∈ _
  rw [← Frame.frob_of, ← map_sub]
  have hp : (G.p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  simpa only [mul_div_cancel₀ _ hp]
    using Tags.frob_mem_depth.mpr (hy z)


/-- Clear the perfections at the (-1) digit of the approximant. -/
lemma digit_poly (y : PL) :
    ∃ n : ℕ, ∃ f : MvPolynomial I O,
      ∀ z : Ω, f.eval z = (Laurent.map (eval z) y).digit (-1) ^ (G.p ^ n) := by
  obtain ⟨n|n,hn,v,hv⟩ := y.exists_clear 1
  · omega
  refine ⟨n, v.coeff n, fun z => ?_⟩
  have e := congrArg (Laurent.map (eval z)) hv
  rw [map_mul, map_pow, map_natCast, Laurent.map_of] at e
  rw [Laurent.digit_eq _ _ _ n _ e (by omega),
    WittVector.digit_pow, WittVector.map_coeff]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
