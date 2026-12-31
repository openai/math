module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Hub
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scale.VolleySupply
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Fit

/-!
# Choose a volley with tiny (normalized) total charges
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

lemma Volley.on (v : Volley) {K : Sky} (hp : K.good v.p) {j} (hj : 1 ≤ j) :
    (v.shot j).On (v.start K) (v.remote K j) :=
  ⟨⟨hp, hj⟩,box_short ..,box_short ..⟩

namespace AuxiliaryRecurrence

open ArithmeticIntersections

variable {s : Scale} {g : Geo} {A : Alphabet} {y : g.F.board.Flag A}
    {b : Box} {R : ℝ} {a : Arc} {d : Side}

variable (y)

def center (v : Volley) (t : Probe g A) : ℝ :=
  refund y (v.start g.K) (v.shot 1) (v.remote g.K 1) t

def rangeGap (v : Volley) (j : ℕ) : ℝ :=
  gap y (v.shot j) (v.start g.K) (v.remote g.K j) ^ 2

lemma center_nonneg (v : Volley) (t : Probe g A) : 0 ≤ center y v t := Beam.rebate_nonneg ..

def err (s : Scale) (R : ℝ) : ℝ := 300 * R^5 * s.d

lemma err_nonneg (s : Scale) (hr : 0 ≤ R) : 0 ≤ err s R := by
  have := s.d_pos; unfold err; positivity

private def area (g : Geo) (v : Volley) (j : ℕ) : ℝ :=
  (v.shot j).area (v.start g.K) (v.remote g.K j)

private def total (t₀ t₁ : Probe g A) (v : Volley) (j : ℕ) : ℝ :=
  area g v 1 * center y v t₀ + area g v 1 * center y v t₁ + area g v j * rangeGap y v j

variable {y} {t₀ t₁ : Probe g A}

private lemma total_bound {v : Volley} (h : v.Aux s a) (hr : 0 ≤ R) {j}
    (hj : 1 ≤ j) (hu : j ≤ v.n)
    (hb : total y t₀ t₁ v j ≤
      s.reward v.reach * s.d * (300 * R^5 * v.center.mass)) :
    center y v t₀ ≤ err s R ∧ center y v t₁ ≤ err s R ∧
      rangeGap y v j ≤ err s R := by
  rw [total, area, area,
    h.toConcentric.area g.K (le_refl 1) h.one,
    h.toConcentric.area g.K hj hu] at hb
  have cost {i} (hi : 1 ≤ i) (hi' : i ≤ v.n) :
      s.reward v.reach * s.d * (300 * R^5 * v.center.mass) ≤ v.area i * err s R :=
    (show _ = (v.center.mass * s.reward v.reach) * err s R by unfold err; ring).le.trans
      (mul_le_mul_of_nonneg_right (h.size hi hi') (err_nonneg s hr))

  have n0 := mul_nonneg (v.area_pos 1).le (center_nonneg y v t₀)
  have n1 := mul_nonneg (v.area_pos 1).le (center_nonneg y v t₁)
  have nj := mul_nonneg (v.area_pos j).le (show 0 ≤ rangeGap y v j from sq_nonneg _)
  have u := hb.trans (cost (le_refl 1) h.one)
  exact ⟨le_of_mul_le_mul_left (by linarith) (v.area_pos 1),
    le_of_mul_le_mul_left (by linarith) (v.area_pos 1),
    le_of_mul_le_mul_left (by linarith [hb.trans (cost hj hu)]) (v.area_pos j)⟩

variable (h : Hub s g y b R a) (h₀ : t₀.Ranged R) (h₁ : t₁.Ranged R)
include h h₀ h₁

private lemma total_sum (B : Finset Nat.Primes)
    (good : ∀ p ∈ B, g.K.good p)
    (aux : ∀ p ∈ B, (s.volley d b p).Aux s a)
    (j : Volley → ℕ) (hj : ∀ v, 2 ≤ j v ∧ j v ≤ s.m) :
    ∑ p ∈ B, total y t₀ t₁ (s.volley d b p) (j (s.volley d b p)) ≤
      300 * R^5 * b.mass := by
  let v (p : B) := s.volley d b p
  let Y (i : B → ℕ) (p : B) := (v p).remote g.K (i p)
  let D (i : B → ℕ) (p : B) := (v p).shot (i p)
  have star {i} (hi : ∀ p, 1 ≤ i p) : Shot.Star (D i) (g.box .low b) (Y i) :=
    ⟨fun p => Volley.on _ (good _ p.property) (hi p), Subtype.val_injective⟩

  have st := star (i := fun _ => 1) (fun _ => le_rfl)
  let i := j ∘ v
  let c (p : B) := (v p).target (i p)
  have i1 (p) : 1 ≤ i p := (hj (v p)).1.trans' (by decide)
  have hv (p : B) : (v p).Aux s a := aux _ p.property
  have len (p) : s.d ≤ (c p).band.len := by
    rw [show (c p).band = _ from (hv p).align (i1 p) (hj _).2, FBand.shift_len]
    exact h.mini.1
  have av (p) : Disjoint a.region (c p).band.region :=
    (hv p).avoid (hj _).1 (hj _).2

  rw [← Finset.sum_attach]
  unfold total
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  exact (add_le_add
    (add_le_add (h.refunds _ _ _ st h₀) (h.refunds _ _ _ st h₁))
    (h.gaps d (D i) c (star i1) len av)).trans_eq (by ring)

theorem pick (P : Finset Nat.Primes) (range : ∀ p ∈ P, s.Range d p)
    (good : ∀ p ∈ P, g.K.good p)
    (supply : 20 * s.M * s.d * s.P d ≤ P.card) :
    ∃ p ∈ P, let v := s.volley d b p
      v.Aux s a ∧ center y v t₀ ≤ err s R ∧ center y v t₁ ≤ err s R ∧
        ∀ j, 2 ≤ j → j ≤ s.m → rangeGap y v j ≤ err s R := by
  have M : (2 : ℝ) ≤ s.m := le_trans (by norm_num) h.large.million
  have ne : (Finset.Icc 2 s.m).Nonempty := Finset.nonempty_Icc.mpr (by exact_mod_cast M)
  choose j hj mx using fun v => Finset.exists_max_image _ (total y t₀ t₁ v) ne
  simp only [Finset.mem_Icc] at hj mx
  have := b.mass_pos; have := h.radius
  obtain ⟨p,hp,hv,fee⟩ := Scale.select h.large h.mid h.mini h.avoid P range supply
    (fun v => total y t₀ t₁ v (j v)) (300 * R^5 * b.mass)
    (by positivity) (fun B subB ha =>
      total_sum h h₀ h₁ B (fun _ hk => good _ (subB hk)) ha j hj)
  obtain ⟨l,u⟩ := hj (s.volley d b p)
  obtain ⟨h0,h1,_⟩ := total_bound hv h.radius ((by decide : 1 ≤ 2).trans l) u fee
  refine ⟨p,hp,hv,h0,h1,fun i hi hi' => ?_⟩
  exact (total_bound hv h.radius ((by decide : 1 ≤ 2).trans hi) hi'
    ((mx _ i ⟨hi,hi'⟩).trans fee)).2.2

end AuxiliaryRecurrence
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
