module

public import OAI.NumberTheory.Langlands.Panel.EvalAPI
public import OAI.NumberTheory.Langlands.Panel.PanelBundle
import OAI.NumberTheory.Langlands.Panel.EvalTools

/-!
# Thin flags compared on fine layouts
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open Real _root_.Filter

@[expose] public section

open Panel

variable {Ω : Type} [Finite Ω] [Nonempty Ω]
variable {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]
variable {P : Panel Ω C D} {X : C} {A η : ℝ}
variable {ι : Type} [Fintype ι] {L : Layout X ι}

structure Booth (P : Panel Ω C D) (X : C) (A η : ℝ) : Prop where
  norm : len C X = 1
  large : 1 ≤ A
  bound : P.rate * log (Nat.card Ω) ≤ A^2
  small : 0 < η
  ok : η ≤ 1
  sparse : P.Sparse

abbrev Flag (P : Panel Ω C D) (X : C) := Score2 (Sb (P.J X))

def noise (A η : ℝ) := evalConst * η * A
def hiss (A η : ℝ) := 2001 * evalConst * η * A * A

def Cheap (z : BookPoint Ω) := z.energy ≤ log (Nat.card Ω)

structure Shot (P : Panel Ω C D) (A η : ℝ) (L : Layout X ι) (x : ι → BookPoint Ω)
    (u : Flag P X) : Prop where
  cheap (i) : Cheap (x i)
  bound : dist u 0 ≤ 1000 * A
  near : dist (P.eval L x) u ≤ noise A η

namespace Booth

variable (b : Booth P X A η)
include b

section
omit [Nonempty Ω] [LengthComplete C] [Fintype ι]

lemma nonneg : 0 ≤ A := zero_le_one.trans b.large

lemma room : 0 ≤ noise A η := mul_nonneg (mul_nonneg evalConst_pos.le b.small.le) b.nonneg

lemma fine (d : L.defect (len C) ≤ η^4) : L.Fine η :=
  ⟨b.small, b.ok, by rw [b.norm]; norm_num, d⟩

lemma drift (h : L.Fine η) : |len C L.obj - 1| ≤ η^4 := by
  rw [← b.norm]
  exact (L.pack.variation_le_defect _).trans h.defect

lemma size (h : L.Fine η) : len C L.obj ≤ 2 := by
  linarith [(abs_le.mp (b.drift h)).2, pow_le_one₀ (n := 4) b.small.le b.ok]

lemma amp {z : BookPoint Ω} (c : Cheap z) : P.amp z ≤ A :=
  (P.amp_le_iff ..).mpr ⟨b.nonneg,
    (mul_le_mul_of_nonneg_left c P.rate_nonneg).trans b.bound⟩

lemma calm {x : ι → BookPoint Ω} (c : ∀ i, Cheap (x i)) : P.Calm x A :=
  ⟨b.nonneg, fun i => b.amp (c i)⟩

end

variable [EvalAPI]

lemma straight (h : L.Fine η) {x} (c : ∀ i, Cheap (x i)) :
    Shot P A η L x (P.eval L x) :=
  ⟨c, (P.evalSpec.thin h (b.calm c)).1, by simpa using b.room⟩

lemma constant [BookAPI] (h : L.Fine η) {z} (c : Cheap z) :
    Shot P A η L (fun _ => z) (P.book X z) := by
  refine ⟨fun _ => c, le_trans ?_ (show A ≤ _ by linarith [b.nonneg]),
    P.eval_dist_book h (b.amp c)⟩
  apply le_of_sq_le_sq _ b.nonneg
  rw [Book.dist_zero_sq, book_rate, b.norm, one_mul]
  exact ((P.amp_le_iff ..).mp (b.amp c)).2

lemma refineShot {κ : Type} [Fintype κ] {M : Layout X κ} {f : ι → κ}
    (h : L.Fine η) (h' : M.Fine η) (r : L.Refines (len C) M f (η^4))
    {x} (c : ∀ i, Cheap (x i)) :
    Shot P A η L (x ∘ f) (P.eval M x) :=
  ⟨fun _ => c _, (P.evalSpec.thin h' (b.calm c)).1, P.evalSpec.refines h h' r (b.calm c)⟩

variable {u v w : Flag P X} {x y z : ι → BookPoint Ω}

lemma pair (h : L.Fine η) (hx : Shot P A η L x u) (hy : Shot P A η L y v) :
    |pairing u v - ∑ i, pairing (P.book (L.split.block i).obj (x i))
      (P.book (L.split.block i).obj (y i))| ≤ hiss A η :=
  P.eval_pair_move h (b.calm hx.cheap) (b.calm hy.cheap) hx.bound hx.near hy.near

lemma add (h : L.Fine η) (hx : Shot P A η L x u) (hy : Shot P A η L y v) (hz : Shot P A η L z w)
    (add : ∀ i Y, coneAdd (P.book Y (x i)) (P.book Y (y i)) = P.book Y (z i)) :
    dist (coneAdd u v) w ≤ 4 * noise A η := by
  have t := (abs_le.mp (P.evalSpec.add_error h (b.calm hx.cheap) (b.calm hy.cheap)
    (b.calm hz.cheap))).2
  simp [add] at t
  rw [dist_comm]
  refine (dist_triangle4 w (P.eval L z) (coneAdd (P.eval L x) (P.eval L y)) _).trans ?_
  rw [dist_comm w, dist_comm (P.eval L z) (coneAdd ..)]
  change _ ≤ noise A η at t
  linear_combination hz.near + t + dist_coneAdd_le (P.eval L x) (P.eval L y) u v
    + hx.near + hy.near

lemma listen (h : L.Fine η) (hx : Shot P A η L x u) (hy : Shot P A η L y v)
    (e : ℝ) (he : 0 ≤ e) (tune : ∀ i Y, dist (P.book Y (x i)) (P.book Y (y i)) ^ 2 ≤ len C Y * e) :
    dist u v ≤ √(2 * e) + 3 * noise A η := by
  have t := (abs_le.mp (P.evalSpec.dist_error h (b.calm hx.cheap) (b.calm hy.cheap))).2
  refine (dist_triangle4 u (P.eval L x) (P.eval L y) v).trans ?_
  rw [dist_comm u]
  have g := mul_le_mul_of_nonneg_right (b.size h) he
  rw [L.split.len_eq, Finset.sum_mul] at g
  have s := sqrt_le_sqrt ((Finset.sum_le_sum (fun i _ => tune i _)).trans g)
  change _ ≤ noise A η at t
  linear_combination hx.near + hy.near + s + t

lemma hear (h : L.Fine η) (hx : Shot P A η L x u) (hy : Shot P A η L y v)
    (hz : Shot P A η L z w) {c e : ℝ} (c0 : 0 ≤ c) (e0 : 0 ≤ e)
    (localize : ∀ i, let Y := (L.split.block i).obj; len C Y * (c-e) ≤
      pairing (P.book Y (x i)) (P.book Y (y i)) +
      pairing (P.book Y (x i)) (P.book Y (z i))) :
    c - (c*η^4 + 2*e + 2*hiss A η) ≤ pairing u v + pairing u w := by
  have d := (abs_le.mp (b.drift h)).1
  have f := b.size h
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => localize i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, show ∑ i, len C (L.split.block i).obj = len C L.obj by
    rw [L.split.len_eq]; rfl] at s
  linear_combination s + c*d + e*f + (abs_le.mp (b.pair h hx hy)).1
    + (abs_le.mp (b.pair h hx hz)).1

end Booth

lemma cheap_point (r : Reading Ω) : Cheap r.point := by
  rw [Cheap, Reading.energy_point, ← sub_nonneg, ← r.energy_negPoint]
  exact BookPoint.energy_nonneg _

lemma cheap_neg (r : Reading Ω) : Cheap r.negPoint := by
  rw [Cheap, r.energy_negPoint]
  exact sub_le_self _ r.part.mass_nonneg

end
end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
