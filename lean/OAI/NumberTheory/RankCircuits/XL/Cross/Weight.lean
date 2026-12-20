module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Three

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)
open Classic

variable {p : Primes} {t : Primes → ℤ_[p]} {s : SymH p t}
variable {B : ℕ} {k : KA} {x y : Fin 4 → ℤ}

open scoped Classical in
def weight (B : ℕ) (k : KA) (x : Fin 4 → ℤ) :
    SymH p t →ₗ[ℤ_[p]] Divs p :=
  if h : ∃ A, Clean B A ∧ mark A = x then
    jumpN two (clipped B h.choose * k) else 0

theorem support_weight (h : weight B k x s ≠ 0) :
    ∃ A, Clean B A ∧ mark A = x := by
  by_contra hn
  rw [weight, dite_eq_right hn] at h
  exact h rfl

theorem weight_mark {A} (h : Clean B A) (k : KA) :
    weight (t := t) B k (mark A) = jumpN two (clipped B A * k) := by
  have hx : ∃ A', Clean B A' ∧ mark A' = mark A := ⟨A,h,rfl⟩
  rw [weight, dite_eq_left hx, mark_injective hx.choose_spec.2]

theorem weight_scale {A} (h : Clean B A) (k : KA) {u : ℕ} (hu : Rough B u) :
    weight (t := t) B k (u • mark A) = weight B k (mark A) := by
  rw [← map_nsmul, show u • A = (u • 1) * A by rw [smul_mul_assoc, one_mul],
    weight_mark ((clean_scalar hu).mul h), weight_mark h, clipped_mul (clean_scalar hu) h, mul_assoc]
  exact LinearMap.ext (jumpN_central two (clipped_central hu) _)

/-- L is a sufficiently deep level modulus (for the residue classes,
we'll double it). -/
structure Mesh (p : Primes) (M B L : ℕ) : Prop where
  odd : 3 ≤ p.val
  small : p.val ≤ B
  ne : L ≠ 0
  dvd : ∀ q : Primes, q.val ≤ B → q.val ∣ L
  level : Level.full L ≤ Level.full M
  coeff : Level.full L ≤ Level.tiny p
  color : Level.full L ≤ Level.tiny two

theorem exists_mesh (hp : 3 ≤ p.val) (M : ℕ) (hb : p.val ≤ B) :
    ∃ L, Mesh p M B L := by
  obtain ⟨C,cn,cle⟩ := (Level.good_full M).exists_full
  let L := B.factorial * C * p.val^2 * two.val^2
  have hn : L ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) cn)
      (pow_ne_zero _ p.property.ne_zero)) (pow_ne_zero _ two.property.ne_zero)
  refine ⟨L,hp,hb,hn,fun q hq => ?_,(Level.full_anti hn ?_).trans cle,
    Level.full_anti hn ?_, Level.full_anti hn (dvd_mul_left ..)⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Nat.dvd_factorial q.property.pos hq) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

variable {M L : ℕ}

namespace Mesh

theorem bound (w : Mesh p M B L) : 2 ≤ B :=
  (Nat.le_of_lt w.odd).trans w.small

theorem vanish (w : Mesh p M B L) (hk : Aimed k)
    (z : ∃ i, res (2*L) x i = 0) :
    weight (t := t) B k x = 0 := by
  refine LinearMap.ext fun s => ?_
  change weight B k x s = 0
  by_contra h
  obtain ⟨A,hA,rfl⟩ := support_weight h
  rw [weight_mark hA] at h
  obtain ⟨i,hi⟩ := z
  have e := mark_odd w.bound hA hk (aimed_of_jumpN h) i
  have d : two.val ∣ 2 * L := dvd_mul_right ..
  have f := congrArg (ZMod.castHom d (ZMod two.val)) hi
  rw [res, map_intCast, map_zero] at f
  exact one_ne_zero (e.symm.trans f)

theorem lift (w : Mesh p M B L) {A} (h : Clean B A)
    (e : res (2*L) (mark A) = res (2*L) y) :
    ∃ A', Clean B A' ∧ mark A' = y ∧ ink (ZMod L) A = ink (ZMod L) A' := by
  obtain ⟨A',rfl,d⟩ := lift_mark _ _ _ e
  exact ⟨_,h.congr w.dvd d,rfl,d⟩

theorem residue_scale (w : Mesh p M B L) (k : KA) (x : Fin 4 → ℤ)
    {u : ℕ} (hu : u ≡ 1 [MOD 2*L]) :
    res (2*L) x = res (2*L) (u • x) ∧
    weight (t := t) B k (u • x) = weight B k x := by
  have rough : Rough B u := by
    intro q d
    by_contra! hq
    have h := hu.of_dvd (dvd_mul_of_dvd_right (w.dvd q hq) 2)
    exact q.property.not_dvd_one ((h.dvd_iff (dvd_refl _)).mp d)
  have e : res (2*L) x = res (2*L) (u • x) := by
    funext i
    simp [res, (ZMod.natCast_eq_natCast_iff ..).mpr hu]
  refine ⟨e, ?_⟩
  by_cases h : ∃ A, Clean B A ∧ mark A = x
  · obtain ⟨A,hA,rfl⟩ := h
    exact weight_scale hA _ rough
  have h' : ¬ ∃ A, Clean B A ∧ mark A = u • x := by
    rintro ⟨A,hA,d⟩
    obtain ⟨A',hA',d',_⟩ := w.lift hA (d ▸ e.symm)
    exact h ⟨A',hA',d'⟩
  rw [weight, dite_eq_right h', weight, dite_eq_right h]

/-- Over one residue class, weights are given by a single matrix
coefficient. At p, the matrix is linear in the input (see the Chart file). -/
theorem move (w : Mesh p M B L) (k : KA) {A} (h : Clean B A)
    (e : res (2*L) (mark A) = res (2*L) y) (s : SymH p t) :
    ∃ A', Clean B A' ∧ mark A' = y ∧
      ∃ g ∈ (Level.full L).ka,
        g = (clipped B A * k)⁻¹ * (clipped B A' * k) ∧
        weight B k y s = weight B k (mark A) (ig g • s) := by
  obtain ⟨A',h',rfl,d⟩ := w.lift h e
  have hg := clipped_congr h h' d k
  refine ⟨_,h',rfl,_,hg,rfl,?_⟩
  rw [weight_mark h', weight_mark h, ← jumpN_shift, mul_inv_cancel_left]
  exact neat_gray two (Level.ga_mono (w.color.trans (Level.tiny_le_neat two))
    ((Level.ig_mem_ga ..).mpr hg))

theorem periodic (w : Mesh p M B L) (k : KA) (hs : Fixed (Level.full M) s)
    (e : res (2*L) x = res (2*L) y) :
    weight B k x s = weight B k y s := by
  have aux {x y} (h : weight B k x s ≠ 0) (e : res (2*L) x = res (2*L) y) :
      weight B k x s = weight B k y s := by
    obtain ⟨A,hA,rfl⟩ := support_weight h
    obtain ⟨_,_,_,g,hg,_,d⟩ := w.move k hA e s
    rw [d, (hs.mono w.level).eq_ig hg]
  by_cases hx : weight B k x s = 0
  · by_cases hy : weight B k y s = 0
    · rw [hx,hy]
    exact (aux hy e.symm).symm
  exact aux hx e

end Mesh

end OAI.NumberTheory.RankCircuits.XL.Cross
