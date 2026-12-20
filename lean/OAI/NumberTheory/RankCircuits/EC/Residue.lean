module
public import Mathlib.RingTheory.Valuation.LocalSubring
public import OAI.NumberTheory.RankCircuits.EC.World
public import OAI.NumberTheory.RankCircuits.EC.Extend
public import OAI.Algebra.Order.MultiplicationBounds

/-!
# Residue maps on finite worlds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Polynomial IsLocalRing

lemma residue_closed {K : Type*} [Field K] [IsAlgClosed K] (R : ValuationSubring K) :
    IsAlgClosed (ResidueField R) := by
  apply IsAlgClosed.of_exists_root
  intro f mf irr
  have liftsF : f ∈ lifts (residue R) := Polynomial.map_surjective _ residue_surjective f
  obtain ⟨g,e,d,m⟩ := lifts_and_degree_eq_and_monic liftsF mf
  have d0 : g.degree ≠ 0 := by rw [d]; exact irr.degree_pos.ne'
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (g.map (algebraMap R K)) (by rw [m.degree_map]; exact d0)
  rw [IsRoot,eval_map] at hx
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral R x from ⟨g,m,hx⟩)
  rw [eval₂_at_apply, map_eq_zero_iff _ (IsFractionRing.injective ..)] at hx
  exact ⟨residue R y,by rw [←e,eval_map,eval₂_at_apply,hx,map_zero]⟩

def residueBall (p : Nat.Primes) : ValuationSubring (Cp p) where
  carrier := {z | ‖z‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' hx hy := (PadicComplex.isNonarchimedean _ _ _).trans (max_le hx hy)
  mul_mem' {x y} hx hy := by
    change ‖x*y‖ ≤ 1
    rw [norm_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy
  mem_or_inv_mem' x := by simp; mist only

def RF (p : Nat.Primes) := ResidueField (residueBall p)

instance (p) : Field (RF p) := inferInstanceAs (Field (ResidueField (residueBall p)))
instance (p) : IsAlgClosed (RF p) := residue_closed _

variable {p : Nat.Primes}

def residueProject (p) : residueBall p →+* RF p := residue _

def liftBall (e : ℂ ≃+* Cp p) : residueBall p →+* ℂ :=
  e.symm.toRingHom.comp (residueBall p).toSubring.subtype

/-- Residue graph. -/
def Red (e : ℂ ≃+* Cp p) (x : ℂ) (r : RF p) : Prop :=
  ∃ z, liftBall e z = x ∧ residueProject p z = r

namespace Red

variable (e : ℂ ≃+* Cp p)

lemma lift_apply (z) : e (liftBall e z) = z := e.apply_symm_apply _

lemma of_int {x} (hx : (World.fin e).v x ≤ 1) : ∃ r, Red e x r :=
  ⟨_, ⟨e x,hx⟩,e.symm_apply_apply _,rfl⟩

lemma surj (r) : ∃ x, Red e x r := by
  obtain ⟨z,h⟩ := residue_surjective (R := ↥(residueBall p)) r
  exact ⟨_,z,rfl,h⟩

lemma zero : Red e 0 0 := ⟨0,map_zero _,map_zero _⟩
lemma one : Red e 1 1 := ⟨1,map_one _,map_one _⟩
lemma nat (n : ℕ) : Red e n n := ⟨n,map_natCast ..,map_natCast ..⟩
lemma int (n : ℤ) : Red e n n := ⟨n,map_intCast ..,map_intCast ..⟩

variable {e} {x y : ℂ} {r s : RF p}

lemma add (hx : Red e x r) (hy : Red e y s) : Red e (x+y) (r+s) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,rfl,rfl⟩ := hy
  exact ⟨u+v,map_add ..,map_add ..⟩

lemma sub (hx : Red e x r) (hy : Red e y s) : Red e (x-y) (r-s) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,rfl,rfl⟩ := hy
  exact ⟨u-v,map_sub ..,map_sub ..⟩

lemma mul (hx : Red e x r) (hy : Red e y s) : Red e (x*y) (r*s) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,rfl,rfl⟩ := hy
  exact ⟨u*v,map_mul ..,map_mul ..⟩

lemma neg (hx : Red e x r) : Red e (-x) (-r) := by simpa using (zero e).sub hx

lemma pow (hx : Red e x r) (n : ℕ) : Red e (x^n) (r^n) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  exact ⟨u^n,map_pow ..,map_pow ..⟩

lemma bound (hx : Red e x r) : (World.fin e).v x ≤ 1 := by
  obtain ⟨u,rfl,-⟩ := hx
  rw [World.v_fin, lift_apply]
  exact u.property

lemma unique (hx : Red e x r) (hy : Red e x s) : r = s := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,h,rfl⟩ := hy
  exact congrArg _ (Subtype.ext (e.symm.injective h.symm))

lemma transfer (hx : Red e x r) (hy : Red e y s) (h : x = y) : r = s :=
  hx.unique (h.symm ▸ hy)

lemma unit (hx : Red e x r) : r ≠ 0 ↔ (World.fin e).v x = 1 := by
  constructor
  · have b := hx.bound
    obtain ⟨z,rfl,rfl⟩ := hx
    intro ne
    obtain ⟨u,h⟩ := ((residue_ne_zero_iff_isUnit z).mp ne).exists_right_inv
    have hu : Red e (liftBall e u) (residueProject p u) := ⟨_,rfl,rfl⟩
    have hz : liftBall e z * liftBall e u = 1 := by rw [←map_mul,h,map_one]
    mist only [congrArg (World.fin e).v hz, b, hu.bound]
  · intro h
    obtain ⟨s,hs⟩ := of_int e (x := x⁻¹) (by mist only [h])
    have nx : x ≠ 0 := by mist +canonProp only [h]
    have eq := (hx.mul hs).transfer (one e) (mul_inv_cancel₀ nx)
    exact left_ne_zero_of_mul (by rw [eq]; exact one_ne_zero)

lemma zero_iff (hx : Red e x r) : r = 0 ↔ (World.fin e).v x < 1 := by
  mist only [hx.unit,hx.bound]

lemma eq_iff (hx : Red e x r) (hy : Red e y s) :
    r = s ↔ (World.fin e).v (x-y) < 1 := by rw [←(hx.sub hy).zero_iff, sub_eq_zero]

lemma close (hx : Red e x r) (h : (World.fin e).v (y-x) < 1) : Red e y r := by
  obtain ⟨s,hs⟩ := of_int e (x := y) (by mist only [h,hx.bound])
  exact (hs.eq_iff hx).mpr h ▸ hs

end Red

instance : CharP (RF p) p.val where
  cast_eq_zero_iff n := by
    obtain ⟨e⟩ := (inferInstance : Nonempty (ℂ ≃+* Cp p))
    exact not_iff_not.mp ((Red.nat e n).unit.trans (World.v_nat_unit e n))

end OAI.NumberTheory.RankCircuits.EC
