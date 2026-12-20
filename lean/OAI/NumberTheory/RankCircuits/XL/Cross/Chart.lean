module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Weight
public import OAI.NumberTheory.RankCircuits.XL.Iw.Beam
public import OAI.NumberTheory.RankCircuits.XL.Classic.Signal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open MvPolynomial

theorem linear_substitution {R I J : Type*} [CommSemiring R] [Nontrivial R] [Fintype I]
    (L : (I → R) →ₗ[R] (J → R)) (f : MvPolynomial J R) :
    ∃ g : MvPolynomial I R, g.totalDegree ≤ f.totalDegree ∧
      ∀ x, eval x g = eval (L x) f := by
  classical
  let e (i : I) (k : I) : R := if i = k then 1 else 0
  let w (j : J) := ∑ i : I, X i * C (L (e i) j)
  have deg (j) : (w j).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun _ _ => (totalDegree_mul ..).trans (by simp)
  have sub (x) (j) : eval x (w j) = L x j := by
    conv => rhs; rw [pi_eq_sum_univ x]
    simp [w, e, Finset.sum_apply]
  refine ⟨eval₂ C w f, ?_, ?_⟩
  · rw [eval₂_eq]
    refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd ..).trans (le_trans ?_ (le_totalDegree hd))
    exact Finset.sum_le_sum fun j _ => (totalDegree_pow ..).trans
      ((Nat.mul_le_mul_left _ (deg j)).trans (mul_one _).le)
  · intro x
    rw [eval₂_eq, eval_eq (L x)]
    simp only [map_sum, map_mul, map_prod, map_pow, sub, eval_C]

open Classic
open Nat (Primes)

variable {p : Primes} {t : Primes → ℤ_[p]} {s : SymH p t} {M B L d : ℕ}

theorem short_shift (hs : Short p M d s) {g : KA} (hg : g ∈ (Level.full M).ka) :
    ig g • s = wheel p (g p) s := by
  have fix : Fixed ((Level.full M).set p ⊥) s :=
    fixed_set_iff.mpr ⟨fun a ha => by rw [Subgroup.mem_bot.mp ha, map_one, one_smul], hs.1⟩
  rw [wheel_apply, ← ig_single, ← inv_smul_eq_iff, ← mul_smul, ← map_inv, ← map_mul]
  apply fix.eq_ig
  rw [Level.mem_ka]
  intro q
  by_cases h : q = p
  · subst q; simp
  · simpa [h] using (Level.mem_ka ..).mp hg q

/-- Row-major vectorization as in Iw. -/
def rowVec (R : Type*) [CommRing R] : Mat R →ₗ[R] (Fin 4 → R) where
  toFun A := ![A 0 0,A 0 1,A 1 0,A 1 1]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- At-p coordinates. -/
def coords (p : Primes) (g : KA) : Fin 4 → ℚ_[p] :=
  rowVec _ (kin p (g p)).mat

theorem coords_entries (g : KA) :
    coords p g = fun i => ((Iw.entries (g p) i : ℤ_[p]) : ℚ_[p]) := by
  funext i; fin_cases i <;> rfl

theorem Mesh.coefficient [Iw.Beam] (w : Mesh p M B L) (hs : Short p M d s)
    (ℓ : SymH p t →ₗ[ℤ_[p]] Divs p) :
    ∃ f : MvPolynomial (Fin 4) ℚ_[p], f.totalDegree ≤ 10 * d ∧
      ∀ g ∈ (Level.full L).ka,
        Divs.reduce p (eval (coords p g) f) = ℓ (ig g • s) := by
  rcases hs.2 with h|h
  · -- Constant
    obtain ⟨a,ha⟩ := Divs.reduce_surjective p (ℓ s)
    refine ⟨C a, by simp, fun g hg => ?_⟩
    have hm := Level.ka_mono w.level hg
    rw [short_shift hs hm, wheel_apply, h _ ((Level.mem_ka ..).mp hm p), eval_C, ha]
  · have smooth : ∃ n, Iw.FixedBall (wheel p) n s := by
      obtain ⟨_,_,hf⟩ := exists_fixed_full s
      exact ⟨_,hf p⟩
    have center (u) : wheel p (GL2.scalar u) s = s :=
      s.centered.stable_center p _ (GL2.scalar_mem_center _)
    obtain ⟨f,fd,fe⟩ := Iw.Beam.lift w.odd smooth center h ℓ
    refine ⟨f,fd,fun g hg => ?_⟩
    rw [short_shift hs (Level.ka_mono w.level hg), coords_entries]
    apply fe
    simpa using w.coeff p ((Level.mem_ka ..).mp hg p)

/-- Coordinates after varying the marker and multiplying the clipped
matrix on both sides by fixed elements. -/
def variation (p : Primes) (l k : KA) : (Fin 4 → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 4 → ℚ_[p]) where
  toFun x := rowVec _ ((kin p (l p)).mat * (unmark _ x * (kin p (k p)).mat))
  map_add' _ _ := by rw [map_add, add_mul, mul_add, map_add]
  map_smul' _ _ := by rw [map_smul, smul_mul_assoc, mul_smul_comm, map_smul]; rfl

theorem variation_at (hb : p.val ≤ B) (l k : KA) {A} (h : Clean B A) :
    variation p l k (fun i => (mark A i : ℚ_[p])) =
      coords p (l * (clipped B A * k)) := by
  have e : (kin p (clipped B A p)).mat = ink _ A := by
    rw [kin, GL2.mat_map, clipped_small h hb, map_ink]
  simp only [variation, LinearMap.coe_mk, AddHom.coe_mk, coords, Pi.mul_apply, map_mul,
    unmark_mark, e]

theorem Mesh.approx [Iw.Beam] (w : Mesh p M B L) {k : KA} (hk : Aimed k)
    (hs : Short p M d s) (ρ : Fin 4 → ZMod (2*L)) :
    ∃ f : MvPolynomial (Fin 4) ℚ_[p],
      f.totalDegree ≤ 10 * d ∧
      ((∃ i, ρ i = 0) → f = 0) ∧
      ∀ x : Fin 4 → ℤ, res (2*L) x = ρ → ∀ u : ℕ, u ≡ 1 [MOD 2*L] →
        Divs.reduce p (eval (fun i => u * (x i : ℚ_[p])) f) = weight B k x s := by
  by_cases hz : ∀ x, res (2*L) x = ρ → weight B k x s = 0
  · exact ⟨0, by simp, fun _ => rfl, fun x e _ _ => by rw [hz x e, map_zero, map_zero]⟩
  push Not at hz
  obtain ⟨x,rfl,hx⟩ := hz
  obtain ⟨A,hA,rfl⟩ := support_weight hx
  -- Use the polynomial at A and vary the marker.
  obtain ⟨f,fd,fe⟩ := w.coefficient hs (weight B k (mark A))
  obtain ⟨F,Fd,Fe⟩ := linear_substitution (variation p (clipped B A * k)⁻¹ k) f
  refine ⟨F,Fd.trans fd,?_,?_⟩
  · intro z
    rw [w.vanish hk z] at hx
    exact (hx rfl).elim
  · intro y ey u hu
    obtain ⟨er,es⟩ := w.residue_scale (t := t) k y hu
    obtain ⟨A',h',d,g,hg,eg,ew⟩ := w.move k hA (ey.symm.trans er) s
    have cast : (fun i => (u : ℚ_[p]) * (y i : ℚ_[p])) = fun i => (mark A' i : ℚ_[p]) := by
      rw [d]; funext i; simp
    rw [cast, Fe, variation_at w.small _ _ h', ← eg, fe g hg, ← ew, es]

end OAI.NumberTheory.RankCircuits.XL.Cross
