module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Chord
public import OAI.NumberTheory.RankCircuits.XL.Auto.Spherical

/-! Semisimplicity for large-prime Hecke on classical forms. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto

namespace Music
open Floor
open scoped ComplexConjugate

variable {f t : Music} {q : Primes}

theorem Cusp.chord_hec (hf : Cusp f) (sf : Sph q f) (st : Sph q t) :
    chord f (Hec q t) = (q.val + 1 : ℂ) * chord f (Wq q 1 • t) := by
  have he (k : Kq q) (y : Music) : hf.chordL (hereK q k • y) = hf.chordL y := by
    change chord f _ = _
    rw [adjoint, ← map_inv, sf _ (by trivial)]
    rfl
  change hf.chordL _ = _ * hf.chordL _
  rw [← st.lower_one_W, Lower_one, map_sum]
  simp_rw [he]; simp

theorem Cusp.adjoint_hec (hf : Cusp f) (ht : Cusp t)
    (sf : Sph q f) (st : Sph q t) (z : Zq q • f = f) :
    chord f (Hec q t) = conj (chord t (Hec q f)) := by
  rw [hf.chord_hec sf st, ht.chord_hec st sf, map_mul, conj_chord, adjoint]
  have h : (Wq q 1)⁻¹ • f = Wq q 1 • f := by
    rw [inv_smul_eq_iff, ← mul_smul, Wq_sq, pow_one, mul_smul, sf _ (by trivial), z]
  rw [h]; simp

theorem jordan {x y : Music} (hx : Cusp x) (hy : Cusp y)
    (sx : Sph q x) (sy : Sph q y) (z : Zq q • y = y)
    {a : ℂ} (tx : Hec q x = a • x + y) (ty : Hec q y = a • y) : y = 0 := by
  by_contra h
  have hn : chord y y ≠ 0 := mt hy.neglect h
  have hpair (t : Music) (ht : Cusp t) (st : Sph q t) :
      hy.chordL (Hec q t) = conj a * hy.chordL t := by
    apply (hy.adjoint_hec ht sy st z).trans
    change conj (ht.chordL _) = _
    rw [ty, map_smul, smul_eq_mul, map_mul, ← show chord t y = ht.chordL y from rfl, conj_chord]
    rfl
  have ha : a = conj a := by
    apply mul_right_cancel₀ hn
    simpa only [ty, map_smul, smul_eq_mul] using! hpair y hy sy
  have herr := hpair x hx sx
  rw [tx, map_add, map_smul, smul_eq_mul, ← ha, add_eq_left] at herr
  exact hn herr

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
