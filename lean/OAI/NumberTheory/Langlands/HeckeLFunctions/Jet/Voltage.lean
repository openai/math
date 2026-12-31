module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Plates.Hessian
public import OAI.NumberTheory.Langlands.ED.Chord
public import OAI.NumberTheory.Langlands.ED.Anomaly

/-!
# Euler crossing differences on vertical pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open CategoryTheory.Langlands

open ED ArithmeticIntersections
open scoped ComplexConjugate ComplexOrder

section
variable {d : Type} [Fintype d] {P : Matrix d d ℂ → ℂ}

private theorem flat (hp : ConeState P) (x y : d → ℂ)
    (h : dxy x x P 0 = 0) : (hp.poly.diff 0 (chord x y)).re = 0 := by
  have nn (t : ℝ) : 0 ≤ (dxy y y P 0).re + t * (hp.poly.diff 0 (chord x y)).re := by
    have g := (hp.deriv ((t : ℂ) • x + y)).base
    simp only [hp.toRect.dxy_add_left, hp.toRect.dxy_add_right,
      hp.toRect.dxy_smul_left, hp.toRect.dxy_smul_right,
      Pi.add_apply, Pi.smul_apply, h,
      smul_eq_mul, Complex.conj_ofReal] at g
    have k := g.1
    simp only [chord, map_add, hp.toRect.diff, Complex.add_re, Complex.zero_re,
      Complex.re_ofReal_mul] at k ⊢
    linarith
  by_contra ne
  have t := nn ((-1 - (dxy y y P 0).re) / (hp.poly.diff 0 (chord x y)).re)
  rw [div_mul_cancel₀ _ ne] at t
  linarith

private theorem chord_zero (hp : ConeState P) (x y u v : d → ℂ)
    (h : dxy x x (dxy u u P) 0 = 0) :
    (hp.poly.hess 0 (chord x y) (dir u u)).re = 0 ∧
    (hp.poly.hess 0 (dir x x) (chord u v)).re = 0 := by
  constructor
  · have f := hp.deriv u
    have g := flat f x y h
    rw [chord, map_add, f.toRect.diff, f.toRect.diff] at g
    rwa [chord, map_add, LinearMap.add_apply, hp.toRect.hess, hp.toRect.hess]
  · have f := hp.deriv x
    rw [dxy_comm] at h
    have g := flat f u v h
    rw [chord, map_add, f.toRect.diff, f.toRect.diff, dxy_comm, dxy_comm v u] at g
    rwa [chord, map_add, hp.toRect.hess, hp.toRect.hess]

private theorem edge (hp : ConeState P) (x y u v : d → ℂ) (a b : ℝ)
    (h : dxy x x (dxy u u P) 0 = 0)
    (k : dxy y y (dxy v v P) 0 = 0) :
    let r := (a : ℂ) • u - (b : ℂ) • v
    let s := (b : ℂ) • u + (a : ℂ) • v
    (dxy (x+y) (x+y) (dxy r r P) 0).re -
      (dxy (x+y) (x+y) (dxy s s P) 0).re =
      -4 * a * b * chordTerm P x y u v +
      (b^2 - a^2) * (dxy x x (dxy v v P) 0 - dxy y y (dxy u u P) 0).re := by
  intro r s
  obtain ⟨h₁,h₂⟩ := chord_zero hp x y u v h
  obtain ⟨h₃,h₄⟩ := chord_zero hp y x v u k
  rw [show chord y x = chord x y from add_comm _ _] at h₃
  rw [show chord v u = chord u v from add_comm _ _] at h₄
  have e : dir r r - dir s s =
      ((b^2 - a^2 : ℝ) : ℂ) • (dir v v - dir u u) - ((2*a*b : ℝ) : ℂ) • chord u v := by
    ext i j
    simp [chord, dir_apply, r, s]
    ring
  have t : dir (x+y) (x+y) = dir x x + dir y y + chord x y := by
    rw [dir_add_left, dir_add_right, dir_add_right, chord]
    abel
  rw [← hp.toRect.hess, ← hp.toRect.hess, ← Complex.sub_re, ← map_sub, e]
  rw [map_sub, map_smul, map_smul, map_sub, t]
  simp only [map_add, LinearMap.add_apply, Complex.add_re, Complex.sub_re, smul_eq_mul,
    Complex.re_ofReal_mul, h₁, h₂, h₃, h₄, hp.toRect.chord_hess hp.real,
    hp.toRect.hess, h, k, Complex.zero_re]
  ring

end

variable [Division] {d : ℕ} {R : Arith} (s : Scalar R)
  (D E : Set (Width (Stamp d))) (A B : Diagram (Stamp d) R.B)

def vplates : Plates d where
  gram := vgram D A
  omega := s.vomega D A

variable {D E A B s}

theorem v_crossings [PencilExtension.{0}] [Division.Laws] [AnomalyAPI] [R.Coherent]
    (hs : s.Valid) (ha : s.Vertical D A) (hb : s.Vertical E B)
    {G : Diagram (Spread d) R.B} (g : IsBox s.target (tensorBi _) D E A B G) :
    Crossings (fun W => (euler brank (joint D E) G W.complex.val).re)
      ((vplates s D A).beta (vplates s E B)) := by
  have a := ha.family hs
  have b := hb.family hs
  have c := (a.box b g).rank_state (zero_mem_joint ha.zero hb.zero)
  intro p
  let X (i : Bool) (r : Fin d) := GaussRat.toComplex ∘ slip i r
  let Y (t : Bool) := GaussRat.toComplex ∘ pin p d t
  refine ⟨fun i t r => (dxy (X i r) (X i r) (dxy (Y t) (Y t)
    (euler brank (joint D E) G)) 0).re, ?_, ?_⟩
  · intro i t r W
    dsimp only
    rw [← c.poly.quadratic_hess (ha.vv_quadratic hs hb g) _ _ _ _ W.complex.val]
    simp only [Width.complex_add, Width.complex_sq, dxy, Complex.sub_re]
    rfl
  intro i r
  dsimp only
  let x := Plates.rowC (some (i,r))
  let u := Plates.rowC (none : Stamp d)
  have xx : X i r = leftRow x + rightRow x := by
    funext j; cases j
    · exact (add_zero _).symm
    · exact (zero_add _).symm
  have yp : Y true = ((p.b : ℝ) : ℂ) • leftRow u + ((p.a : ℝ) : ℂ) • rightRow u := by
    funext j
    cases j <;> simp [Y, u, Plates.rowC, pin, leftRow, rightRow, Rat.smul_def]
  have yn : Y false = ((p.a : ℝ) : ℂ) • leftRow u - ((p.b : ℝ) : ℂ) • rightRow u := by
    funext j
    cases j <;> simp [Y, u, Plates.rowC, pin, leftRow, rightRow, Rat.smul_def]
  have l := PolySplit.left (a.split_rank b g) u u
  have r' := PolySplit.right (a.split_rank b g) u u
  rw [xx, yp, yn, edge c]
  · rw [chordTerm, ha.vv_dxy hs hb g, ha.vv_dxy_cross hs hb g, ← hb.conj_vgram hs x u]
    rw [(r'.left x x).zero, (l.right x x).zero, ha.dxy_eq, hb.dxy_eq, ha.dxy_eq, hb.dxy_eq]
    change _ = 4 * ((p.a : ℝ) * p.b *
      (vgram D A x u * conj (vgram E B x u) + s.vomega D A x u * conj (s.vomega E B x u)).re +
      ((p.b : ℝ)^2 - (p.a : ℝ)^2)/4 *
        (vgram D A x x * vgram E B u u - vgram D A u u * vgram E B x x).re)
    rw [Complex.add_re, Complex.neg_re, Complex.neg_re]
    ring
  · rw [(l.left x x).zero, dxy, ha.dxy_eq, ha.dxy_eq, sub_self, zero_mul]
  · rw [(r'.right x x).zero, dxy, hb.dxy_eq, hb.dxy_eq, sub_self, mul_zero]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
