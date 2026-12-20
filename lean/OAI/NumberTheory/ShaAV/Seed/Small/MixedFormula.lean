module

public import OAI.NumberTheory.ShaAV.Line.ShiftMetric
import Mathlib.NumberTheory.SumFourSquares

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits.EC

namespace SAV.SeedSmall

structure Shape (n : ℕ) where
  d : Fin 4 → ℕ
  eqn : n^2 = 2 + ∑ j, (d j)^2

lemma Shape.exists {n : ℕ} (h : 2 ≤ n) : Nonempty (Shape n) := by
  obtain ⟨a,b,c,d,e⟩ := Nat.sum_four_squares (n^2 - 2)
  refine ⟨⟨![a,b,c,d], ?_⟩⟩
  rw [Fin.sum_univ_four]
  change n^2 = 2 + (a^2+b^2+c^2+d^2)
  rw [e, Nat.add_sub_of_le (show 2 ≤ n^2 by nlinarith)]

namespace Shape
open ShiftAlgebra

variable {n : ℕ} (S : Shape n)

def m : Fin 6 → ℕ := Fin.cons 1 (Fin.cons 1 S.d)

lemma m_le (hn : 2 ≤ n) (j : Fin 6) : S.m j ≤ n := by
  refine Fin.cases (show 1 ≤ n by omega) (fun j => ?_) j
  refine Fin.cases (show 1 ≤ n by omega) (fun j => ?_) j
  simp only [m, Fin.cons_succ]
  have h : (S.d j)^2 ≤ ∑ j, (S.d j)^2 :=
    Finset.single_le_sum (f := fun j => (S.d j)^2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  nlinarith [S.eqn]

def t (n : ℕ) : Fin 6 → ℕ := Fin.cons 0 (Fin.cons n 0)

variable {A : Type*} [AddCommGroup A]

def factor (x y : A) (j : Fin 6) : A := S.m j • x - t n j • y

lemma ratio_mixed {G : Type*} [CommGroup G] (H : A → G) (x y : A) :
    ratio n (H x) (H y) (H (x+y)) (H (x - n • y)) /
      ratio n (H y) (H x) (H (y+x)) (H (y - n • x)) /
      (H y ^ (n^2) / H (n • y)) *
      ∏ j, H x ^ ((S.d j)^2) / H (S.d j • x) =
    (H (y - n • x) * H (n • y)) / (H y * ∏ j, H (S.factor x y j)) := by
  rw [add_comm y x, mixed n S.d S.eqn]
  rw [Fin.prod_univ_succ (n := 5), Fin.prod_univ_succ (n := 4)]
  simp [factor, m, t]

variable {X : AV}

/-- Mixed scalar. -/
def frame (x y : X) : ℂ :=
  X.shift n x y / X.shift n y x / X.normer n y * ∏ j, X.normer (S.d j) x

/-- One of the mixed sections (up to a constant scaling). -/
def raw (i : Fin 6 → X.ι) (x y : X) : ℂ :=
  S.frame x y * ∏ j, X.coord (S.factor x y j) (i j)

variable [X.Standard]

lemma raw_act {g : AutC} (hg : X.Stable g) (i : Fin 6 → X.ι) (x y : X) :
    S.raw i (X.act g x) (X.act g y) = g (S.raw i x y) := by
  simp only [raw, frame, factor, ←hg.act_nsmul, ←hg.act_sub, hg.coord_act,
    hg.shift_act, hg.normer_act, map_mul, map_div₀, map_prod]

variable [X.Algebraic] [MetricKit]

lemma frame_norm (w : World) (x y : X) :
    w.v (S.frame x y) =
      X.weight w y * (∏ j, X.weight w (S.factor x y j)) /
        (X.weight w (y - n • x) * X.weight w (n • y)) := by
  simp only [frame, map_mul, map_div₀, map_prod, AV.shift_norm, AV.normer_norm]
  simp only [←Units.coe_prod, ←Units.val_mul, ←Units.val_div_eq_div_val, ratio_mixed]
  simp only [Units.coe_prod, Units.val_mul, Units.val_div_eq_div_val, AV.inverseWeight_val,
    Finset.prod_inv_distrib, ←mul_inv, inv_div_inv]

lemma raw_norm (w : World) (i : Fin 6 → X.ι) (x y : X) :
    w.v (S.raw i x y) * X.weight w (y - n • x) =
      X.weight w y / X.weight w (n • y) *
      ∏ j, (X.weight w (S.factor x y j) * w.v (X.coord (S.factor x y j) (i j))) := by
  rw [raw, map_mul, frame_norm, map_prod, Finset.prod_mul_distrib]
  have hv := (X.weight_pos w (y - n • x)).ne'
  field_simp

lemma raw_upper (w : World) (i : Fin 6 → X.ι) (x y : X) :
    X.size w y / X.size w (n • y) * w.v (S.raw i x y) * X.weight w (y - n • x) ≤
      X.slack w ^ 8 := by
  have hp : ∏ j, (X.weight w (S.factor x y j) * w.v (X.coord (S.factor x y j) (i j)))
      ≤ X.slack w ^ 6 := by
    simpa using (Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => by mist only)
      (fun j _ => X.weight_coord_le w (S.factor x y j) (i j)))
  mist only [S.raw_norm w i x y, hp, X.weight_upper w y, X.weight_lower w (n • y)]

lemma raw_lower (w : World) (x y : X) :
    ∃ i, (X.slack w ^ 8)⁻¹ ≤
      X.size w y / X.size w (n • y) * w.v (S.raw i x y) * X.weight w (y - n • x) := by
  choose i hi using fun j => X.exists_peak w (S.factor x y j)
  have hp : ((X.slack w)⁻¹) ^ 6 ≤
      ∏ j, (X.weight w (S.factor x y j) * w.v (X.coord (S.factor x y j) (i j))) := by
    simp_rw [(hi _).eq]
    simpa using (Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => by mist only)
      (fun j _ => X.weight_lower w (S.factor x y j)))
  refine ⟨i, ?_⟩
  mist only [S.raw_norm w i x y, hp, X.weight_lower w y, X.weight_upper w (n • y)]

end Shape
end SAV.SeedSmall
