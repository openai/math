module

public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Kit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Velo

lemma ray_linear {f : ℝ → ℝ} (z : f 0 = 0)
    (conc : ∀ x y t, UnitSeg t → (1-t)*f x + t*f y ≤ f ((1-t)*x+t*y))
    (sync : ∀ x, 0 ≤ f x + f (-x)) (t : ℝ) :
    f t = t*f 1 := by
  have odd x : f (-x) = -f x := by
    have h := conc x (-x) (1/2) half
    rw [show (1-1/2)*x+1/2*(-x)=0 by ring, z] at h
    linarith only [h, sync x]
  have small {s} (hs : UnitSeg s) x : f (s*x) = s*f x := by
    have k y : s*f y ≤ f (s*y) := by simpa [z] using conc 0 y s hs
    have h := k (-x)
    rw [mul_neg s x, odd (s*x), odd] at h
    exact le_antisymm (by linarith only [h]) (k x)
  have pos s (hs : 0 ≤ s) : f s = s*f 1 := by
    rcases le_total s 1 with he|he
    · simpa using small ⟨hs,he⟩ 1
    · have p : 0 < s := lt_of_lt_of_le zero_lt_one he
      have h := small (s := s⁻¹) ⟨by positivity, inv_le_one_of_one_le₀ he⟩ s
      rw [inv_mul_cancel₀ p.ne'] at h
      rw [h, ← mul_assoc, mul_inv_cancel₀ p.ne', one_mul]
  rcases le_total 0 t with ht|ht
  · exact pos t ht
  · have h := pos (-t) (neg_nonneg.mpr ht)
    rwa [odd, neg_mul, neg_inj] at h

variable {P : Type*} [Lattice P] [Zero P] [Kit P] {V : Type} [AddCommGroup V]

/-- Through the origin, with translation-invariant distance. -/
structure Rigid (F : V → P) : Prop where
  base : F 0 = 0
  move (x y d : V) : D (F (x+d)) (F (y+d)) = D (F x) (F y)

variable {F : V → P}

/-- Parallelogram inequality, one side. -/
lemma Rigid.sync (h : Rigid F) (x y : V) :
    0 ≤ pair (F x) (F y) + pair (F (-x)) (F y) := by
  have q := D_quad (F x) (F y) (F 0) (F (x+y))
  have e := h.move (-x) y x
  have e1 := h.move 0 y x
  have e2 := h.move (-x) 0 (x+y)
  rw [neg_add_cancel, add_comm y x] at e
  rw [zero_add, add_comm y x] at e1
  rw [← add_assoc, neg_add_cancel, zero_add, zero_add] at e2
  rw [e, e1, e2, h.base, D_sym 0] at q
  unfold pair
  linear_combination q/2

variable [Module ℝ V]

def Speed (F : V → P) (x : V) : Prop :=
  ∀ t : ℝ, D (F (t • x)) 0 = t^2 * D (F x) 0

/-- Flat: isometric copy of a seminormed real space. -/
structure Flat (F : V → P) : Prop extends Rigid F where
  speed (x : V) : Speed F x

lemma Rigid.runs (h : Rigid F) {x : V} (hx : Speed F x) :
    Runs (fun t => F (t • x)) (D (F x) 0) := by
  intro s t
  dsimp
  rw [← h.move _ _ (-(t • x)), add_neg_cancel, ← sub_eq_add_neg, ← sub_smul, h.base, hx]

lemma Rigid.pair_scale (h : Rigid F) {x : V} (hx : Speed F x) (s : ℝ) (y : V) :
    pair (F (s • x)) (F y) = s * pair (F x) (F y) := by
  conv => rhs; rw [← one_smul ℝ x]
  refine ray_linear (f := fun t => pair (F (t • x)) (F y)) (by simp [h.base]) ?_ ?_ _
  · intro a b t ht
    unfold pair
    rw [hx a, hx b, hx]
    have q := cat (F (a • x)) (F (b • x)) (F y) ht
    rw [(h.runs hx).seg_eq a b ht, h.runs hx a b] at q
    linear_combination q/2
  · intro t; simpa only [neg_smul] using h.sync (t • x) y


lemma Rigid.speed_add (h : Rigid F) {x y : V} (hx : Speed F x) (hy : Speed F y) :
    Speed F (x+y) := by
  have c (t : ℝ) :
      D (F (t • (x+y))) 0 =
      t^2 * (D (F x) 0 + D (F y) 0 + 2 * pair (F y) (F x)) := by
    have p := h.pair_scale hx t ((-t) • y)
    rw [pair_sym (F x), h.pair_scale hy] at p
    unfold pair at p ⊢
    have m := h.move (t • x) ((-t) • y) (t • y)
    rw [← smul_add, neg_smul, neg_add_cancel, h.base] at m
    rw [hx, hy, neg_smul, ← m] at p
    linear_combination -2*p
  have e := c 1
  rw [one_smul, one_pow, one_mul] at e
  intro t; rw [c, e]

namespace Flat

lemma pair_smul (h : Flat F) (t : ℝ) (x z : V) :
    pair (F (t • x)) (F z) = t * pair (F x) (F z) :=
  h.toRigid.pair_scale (h.speed x) t z

lemma chord (h : Flat F) (x y z : V) (t : ℝ) :
    D (F ((1-t) • x + t • y)) (F z) =
      (1-t)*D (F x) (F z) + t*D (F y) (F z) - t*(1-t)*D (F x) (F y) := by
  rw [← h.move _ z (-x), ← h.move x z (-x), ← h.move y z (-x), ← h.move x y (-x),
    add_neg_cancel, h.base, D_sym 0, D_sym 0,
    show (1-t) • x + t • y + -x = t • (y + -x) by module]
  have p := h.pair_smul t (y + -x) (z + -x)
  unfold pair at p
  rw [h.speed] at p
  linear_combination -2*p

lemma pair_chord (h : Flat F) (x y z : V) (t : ℝ) :
    pair (F ((1-t) • x + t • y)) (F z) =
      (1-t)*pair (F x) (F z) + t*pair (F y) (F z) := by
  unfold pair
  have c := h.chord x y 0 t
  rw [h.base] at c
  rw [c, h.chord x y z]
  ring

lemma seg_eq (h : Flat F) (x y : V) {t} (ht : UnitSeg t) :
    seg (F x) (F y) t = F ((1-t) • x + t • y) := by
  apply eq_of_D
  refine le_trans (cat _ _ _ ht) ?_
  rw [← h.chord, D_self]

lemma line (h : Flat F) (x v : V) :
    Runs (fun t => F (x+t • v)) (D (F v) 0) := by
  intro s t
  dsimp only
  rw [add_comm x, add_comm x, h.move]
  exact h.toRigid.runs (h.speed v) s t

end Flat

lemma Runs.flat {g : ℝ → P} {k} (h : Runs g k) (hg : g 0 = 0) :
    Flat g where
  base := hg
  move := by
    intro x y d
    rw [h, h x y]
    ring
  speed := by
    intro x t
    rw [← hg, h, h x, smul_eq_mul]
    ring

lemma Flat.grid {G : V × ℝ → P} (h : Flat F)
    (base : ∀ x, G (x,0) = F x) {k}
    (vert : ∀ x, Runs (fun t => G (x,t)) k)
    (sync : ∀ x y, ∃ M, ∀ t, D (G (x,t)) (G (y,t)) ≤ M) :
    Flat G := by
  have v x s t : D (G (x,s)) (G (x,t)) = (s-t)^2*k := vert x s t
  have fixed x y t : D (G (x,t)) (G (y,t)) = D (F x) (F y) := by
    rw [← base, ← base]
    obtain ⟨_,he⟩ := sync x y
    exact (vert x).parallel (vert y) he t 0
  have horiz x d t : Runs (fun s => G (x+s • d,t)) (D (F d) 0) := by
    intro a b
    dsimp only
    rw [fixed]
    exact h.line x d a b
  have slide x y d t u :
      D (G (x+d,t)) (G (y+d,u)) = D (G (x,t)) (G (y,u)) := by
    have hp := (horiz x d t).parallel (horiz y d u)
      (M := 2 * (D (F x) (F y) + (t-u)^2*k))
      (fun s => by
        refine le_trans (D_triangle _ (G (y+s • d,t)) _) ?_
        rw [fixed, v, h.move]) 1 0
    simpa only [zero_smul, one_smul, add_zero] using hp
  have hr : Rigid G := by
    refine ⟨(base 0).trans h.base, ?_⟩
    rintro ⟨x,a⟩ ⟨y,b⟩ ⟨d,c⟩
    change D (G (x+d,a+c)) (G (y+d,b+c)) = _
    rw [slide]
    obtain ⟨_,he⟩ := sync x y
    exact (vert x).parallel_shift (vert y) he a b c
  refine ⟨hr, ?_⟩
  rintro ⟨x,t⟩
  rw [show (x,t)=(x,0)+(0,t) by simp]
  apply hr.speed_add
  · intro s
    rw [Prod.smul_mk, smul_zero, base, base, h.speed]
  · intro s
    rw [Prod.smul_mk, smul_zero, smul_eq_mul, ← show G (0,0)=0 from hr.base, v, v]
    ring

lemma Flat.unit (h : Flat F) :
    Flat (fun p : V × ℝ => shift (F p.1) p.2) := by
  refine h.grid (fun _ => shift_zero _) (fun x => runs_shift (F x)) ?_
  intro x y
  refine ⟨D (F x) (F y), ?_⟩
  exact fun t => by simp [D_shift₂]

/-- Add the absolute value of the velocity in one direction to the flat. -/
def band (F : V → P) (v : V) (p : V × ℝ) : P :=
  fold p.2 (F (p.1 + p.2 • v)) (F (p.1 + (-p.2) • v))

omit [Zero P] [Kit P] in
lemma band_zero (F : V → P) (v x : V) : band F v (x,0) = F x := by simp [band]

lemma Flat.band_flat (h : Flat F) (v : V) : Flat (band F v) := by
  refine h.grid (band_zero F v) (fun x => (h.line x v).folded) ?_
  intro x y
  exact ⟨D (F x) (F y) + D (F x) (F y), fun t =>
    le_trans (D_fold ..) (by rw [h.move, h.move])⟩

omit [Zero P] [Kit P] in
lemma band_join (F : V → P) (x y : V) (t : ℝ) :
    band F ((1/2 : ℝ) • (x-y)) (t • ((1/2 : ℝ) • (x+y), (1:ℝ))) =
      fold t (F (t • x)) (F (t • y)) := by
  simp only [band, Prod.smul_mk, smul_eq_mul, mul_one]
  congr 2 <;> module

end OAI.NumberTheory.RankCircuits.Velo
