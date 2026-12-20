/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Palette.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Palette

open NSA Growth HX HX.Obj Square Cabinet Tango
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]
  (P : Palette R ι)

variable (E : EC.Env)

/-- Coefficients with ℓ-power denominator. -/
def pigment : Subring ℝ where
  carrier := {x | ∃ n : ℕ, ∃ a : ℤ, (a : ℝ) = E.ℓ^n * x}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨0,1,by simp⟩
  neg_mem' := by rintro _ ⟨n,a,p⟩; exact ⟨n,-a,by simp [p]⟩
  add_mem' := by
    rintro x y ⟨n,a,p⟩ ⟨m,b,q⟩
    refine ⟨n+m,E.ℓ^m*a+E.ℓ^n*b,?_⟩
    push_cast; rw [pow_add,p,q]; ring
  mul_mem' := by
    rintro x y ⟨n,a,p⟩ ⟨m,b,q⟩
    refine ⟨n+m,a*b,?_⟩
    rw [Int.cast_mul,p,q,pow_add]; ring

theorem fine (ε : ℝ) (e : 0 < ε) :
    ∃ n : ℕ, 0 < (n:ℝ) ∧ (n:ℝ)⁻¹ ∈ pigment E ∧ (n:ℝ)⁻¹ < ε := by
  have l : (1:ℝ) < E.ℓ := by exact_mod_cast E.ell.prop.one_lt
  obtain ⟨m,a⟩ := pow_unbounded_of_one_lt ε⁻¹ l
  have b : (0:ℝ) < E.ℓ^m := pow_pos (by linarith) _
  refine ⟨E.ℓ^m,?_⟩
  rw [Nat.cast_pow]
  exact ⟨b,⟨m,1,by simp [b.ne']⟩,(inv_lt_comm₀ b e).mpr a⟩

theorem den (z : ι → ℝ) (hz : Admits (pigment E) z) :
    ∃ m : ℕ, ∃ a : ι → ℤ, ∀ i, (a i : ℝ) = ((2*E.ℓ^m:ℕ):ℝ) * z i := by
  choose n a h using
    (show ∀ i, ∃ n : ℕ, ∃ a : ℤ, (a:ℝ) = E.ℓ ^ n * (2*z i) from hz)
  let m := Finset.univ.sup n
  refine ⟨m,fun i => E.ℓ^(m-n i)*a i,fun i => ?_⟩
  have l : n i ≤ m := Finset.le_sup (Finset.mem_univ i)
  push_cast
  rw [h,←mul_assoc,←pow_add,Nat.sub_add_cancel l]
  ring

def tone (z : Ink) (x : ℝ) : Ink := ★(x • z)

def ink : (ι → ℝ) →+ Ink where
  toFun f := ∑ i, tone (P.y i) (f i)
  map_zero' := Finset.sum_eq_zero fun _ _ => by rw [Pi.zero_apply,tone]; standardize; simp
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [Pi.add_apply]; unfold tone; standardize; exact add_smul ..

theorem ink_cast (a : ι → ℤ) :
    P.ink (fun i => (a i:ℝ)) = ∑ i, a i • P.y i := by
  exact Finset.sum_congr rfl fun _ _ => by unfold tone; standardize; exact Int.cast_smul_eq_zsmul ..

theorem ink_unit (i) : P.ink (unit i) = P.y i := by
  have e : unit i = fun j => (((Pi.single i (1 : ℤ) : ι → ℤ) j : ℤ) : ℝ) := by
    ext j; simp [unit,Pi.single_apply]
  rw [e,ink_cast]
  simp [Pi.single_apply]

private theorem seed_nsmul {z : Ink} (h : Seed E z) (n : ℤ) : Seed E (n • z) := by
  standardize with h; rw [map_zsmul]; exact zsmul_mem h _

open Igneous
open scoped Igneous ScaleSeq

private theorem paint {z : Ink} (m : ℕ) (h : Seed E ((2*E.ℓ^m) • z)) :
    Paint E z := by
  have a : std (m:ℝ) ≤ depthN E := by trop
  standardize with a h
  let J := capture
  have b : E.ℓ^m ∣ J.d := pow_dvd_pow _ (by exact_mod_cast a)
  obtain ⟨k,e⟩ := b
  have d : J.d*(2*E.ℓ^m) ∣ J.paintN := ⟨4*k,by unfold EC.Job.paintN; rw [e]; ring⟩
  rw [map_nsmul,E.nsmul_level] at h
  exact E.level_mono d h

private theorem hue (n : ℕ) (z : Ink) :
    R.q (n • z) = std ((n:ℝ)^2) * R.q z := by
  unfold Rotor.q
  rw [show tint C.E (n • z) = std ((n:ℝ)^2) * tint C.E z by
    standardize; rw [map_nsmul,C.E.height_nsmul]]
  ring

abbrev Allowed (C : Cabinet) := @Admits ι (pigment C.E)

theorem scale (z : ι → ℝ) (h : Allowed C z) :
    Paint C.E (P.ink z) ∧ HasSt (R.q (P.ink z)) (P.ρ * mass z) := by
  obtain ⟨m,a,e⟩ := den C.E z h
  let n := 2 * C.E.ℓ ^ m
  have b : n • P.ink z = ∑ i, a i • P.y i := by
    rw [← P.ink_cast,← map_nsmul]; congr 1; ext i; simp [e,n]
  constructor
  · apply paint C.E m
    rw [b]
    suffices ∀ s : Finset ι, Seed C.E (∑ i ∈ s, a i • P.y i) from this _
    intro s; induction s using Finset.induction_on with
    | empty => simpa using seed_zero C.E
    | @insert i s p ih => rw [Finset.sum_insert p]; exact (seed_nsmul _ (P.seed i) _).add ih
  have d : (0:ℝ) < (n:ℝ)^2 := by
    have := C.E.ell.prop.pos; unfold n; positivity
  have g := P.gram a
  rw [← b,hue,show (∑ i, (a i:ℝ)^2) = mass z * (n:ℝ)^2 by
    unfold mass n; simp only [e,mul_pow]; rw [← Finset.mul_sum,mul_comm]] at g
  have t := g.div (.of_std _) d.ne'
  rw [mul_div_cancel_left₀ _ (by standardize; exact d.ne'),
    ← mul_assoc,mul_div_cancel_right₀ _ d.ne'] at t
  exact t

theorem ink_mark {z} (h : Allowed C z) : R.Mark (P.ink z) :=
  ⟨(P.scale z h).1,by trop only [(P.scale z h).2.bdd]⟩

theorem charge {z} (h : Allowed C z) :
    HasSt (R.charge (P.ink z)) (P.ρ * mass z) := by
  rw [(P.ink_mark h).eq]
  rtrop only [(P.scale z h).2]

theorem mark_seed (i) : R.Mark (P.y i) := P.ink_unit i ▸ P.ink_mark (Admits.unit i)
