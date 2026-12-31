module

public import OAI.NumberTheory.Langlands.Near.Stack

/-!
# Specialization bounds
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

namespace Growth

variable {M : Type} [Norm M] {R : ℝ} {x y : ℕ → M}

lemma image (h : Growth R x) {N : Type} [Norm N] {w : ℕ → N}
    {a : ℝ} (an : 0 ≤ a) (e : ∀ i, ‖w i‖ ≤ a*‖x i‖) :
    Growth R w := by
  obtain ⟨b,bn,f⟩ := h
  exact ⟨a*b,mul_nonneg an bn,fun i => by
    rw [mul_assoc]; exact (e i).trans (mul_le_mul_of_nonneg_left (f i) an)⟩

end Growth

namespace Growth

variable {M : Type} [NormedAddCommGroup M] {R : ℝ} {x y : ℕ → M}

lemma sub (h : Growth R x) (g : Growth R y) :
    Growth R (fun i => x i - y i) := by
  obtain ⟨a,an,f⟩ := h
  obtain ⟨b,bn,e⟩ := g
  exact ⟨a+b,add_nonneg an bn,fun i => by
    rw [add_mul]
    exact (norm_sub_le ..).trans (add_le_add (f i) (e i))⟩

lemma shift (h : Growth R x) (hr : 0 ≤ R) :
    Growth R (fun i => x (i+1)) := by
  obtain ⟨a,an,f⟩ := h
  exact ⟨a*R,mul_nonneg an hr,fun i => by rw [mul_assoc,← pow_succ']; exact f _⟩

lemma const (x : M) (hr : 1 ≤ R) :
    Growth R (fun _ => x) :=
  ⟨‖x‖, norm_nonneg _,fun _ => le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hr)⟩

lemma smul {B : Type} [NormedRing B] [Module B M] [IsBoundedSMul B M]
    (h : Growth R x) (a : B) : Growth R (fun i => a • x i) :=
  h.image (norm_nonneg _) (fun _ => norm_smul_le a _)

lemma square_mul {E : Type} [NormedRing E] {x y : ℕ → E}
    (h : Growth R x) (g : Growth R y) :
    Growth (R^2) (fun i => x i * y i) := by
  obtain ⟨a,an,f⟩ := h
  obtain ⟨b,bn,e⟩ := g
  refine ⟨a*b,mul_nonneg an bn,fun i => ?_⟩
  rw [sq,mul_pow,mul_mul_mul_comm]
  exact (norm_mul_le ..).trans (mul_le_mul (f i) (e i) (norm_nonneg _)
    ((norm_nonneg _).trans (f i)))

end Growth

open Filter Topology

open ArithmeticGeometry.Langlands.FF NearDisc
open scoped Analysis.Langlands.MNA

variable {p n : ℕ} [Fact p.Prime] [Theory] {I : Region} [I.IsBounded]
  {H : Type} [Group H] [TopologicalSpace H]

namespace Trail

variable {T : Trail p n H} {u v w : Bool} {X Y : Panel p n I H} {K : ℝ}
  {R : ℝ} {s : Snow p × H}

namespace Rail

variable (r : T.Rail I K)
include r

private lemma budget {f} (h : ∀ i, T.Deep (I:=I) u v (i+1) (f i))
    (g : Growth R f) (s : Snow p × H) :
    ∃ a, ∀ i, ‖see s (f i)‖ ≤ a * (‖ice I s.1‖*R)^i := by
  obtain ⟨a,_,e⟩ := g
  refine ⟨a, fun i => ?_⟩
  rw [mul_pow, mul_left_comm]
  exact (r.eval_bound ((h i).mono i.le_succ) s).trans
    (mul_le_mul_of_nonneg_left (e i) (by positivity))

lemma equal {f} (h : ∀ i, T.Deep (I:=I) u v (i+1) (f i))
    (g : Growth R f) (rp : 0 ≤ R)
    (small : ‖ice I s.1‖*R < 1)
    {y z} (t : Tendsto (fun i => see s (f i)) atTop (𝓝 (y-z))) :
    y = z := by
  obtain ⟨a,b⟩ := budget r h g s
  refine sub_eq_zero.mp (tendsto_nhds_unique t (squeeze_zero_norm b ?_))
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) small).const_mul a

lemma converges {f x} (h : T.Stack (I:=I) R u v x f)
    (rp : 0 ≤ R) (small : ‖ice I s.1‖*R < 1) :
    ∃ y, Tendsto (fun i => see s (f i)) atTop (𝓝 y) := by
  have d (i) : T.Deep u v (i+1) (f i - f (i+1)) :=
    r.compare (h.jet _) ((h.jet _).mono (Nat.le_succ _)) (by rw [h.center,h.center])
  obtain ⟨a,b⟩ := budget r d (h.growth.sub (h.growth.shift rp)) s
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ a small fun i => ?_)
  rw [dist_eq_norm, ← map_sub]
  exact b i

lemma inverse {f g} {a : Glass p I}
    (h : T.Stack (I:=I) R v u (a • 1) f) (k : T.Stack (I:=I) R u v (a • 1) g)
    (rp : 1 ≤ R) (small : ‖ice I s.1‖*R^2 < 1)
    {y z} (tf : Tendsto (fun i => see s (f i)) atTop (𝓝 y))
    (tg : Tendsto (fun i => see s (g i)) atTop (𝓝 z)) :
    y*z = (a*a) • 1 := by
  have d (i) : T.Deep u u (i+1) (f i*g i - (a*a) • 1) :=
    r.compare ((h.jet i).mul (k.jet i)) (Jet.one.smul _) (by
      rw [map_mul,h.center,k.center,map_smul,map_one,smul_mul_assoc,one_mul,mul_smul])
  refine r.equal d ((h.growth.square_mul k.growth).sub
    (Growth.const _ (one_le_pow₀ rp))) (sq_nonneg _) small ?_
  simp only [map_sub,map_mul,map_smul,map_one]
  exact (tf.mul tg).sub tendsto_const_nhds

lemma pivot {f x} (h : T.Stack (I:=I) R u v x f)
    (rp : 0 ≤ R) (small : ‖ice I s.1‖*R < 1)
    {y} (t : Tendsto (fun i => see s (f i)) atTop (𝓝 y)) {z} (hz : Looping z) :
    Tendsto (fun i => see (z*s.1,s.2) (f i)) atTop (𝓝 y) := by
  obtain ⟨a,b⟩ := budget r (fun i => r.looping (h.jet i) hz)
    ((h.growth.image zero_le_one (fun i => by rw [one_mul]; exact spin_le ..)).sub h.growth) s
  simp only [map_sub,see_spin] at b
  have d := squeeze_zero_norm b (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) small).const_mul a)
  simpa using d.add t

lemma windy_limit {t : Glass p I} {d : ℕ} {f}
    (h : T.Stack (I:=I) R u v (t^d • 1) f)
    (g : T.Gust t) (rp : 0 ≤ R) (small : ‖ice I s.1‖*R < 1)
    (b : Growth R (fun i => g.flow (f i)))
    {y z} (tf : Tendsto (fun i => see s (f i)) atTop (𝓝 y))
    (tg : Tendsto (fun i => see s (g.flow (f i))) atTop (𝓝 z)) :
    z = g.χ^d • y := by
  refine r.equal (fun i => r.windy g (h.jet i) (h.center i))
    (b.sub (h.growth.smul _)) rp small ?_
  simp only [map_sub,map_smul]
  exact tg.sub (tendsto_const_nhds.smul tf)

end Rail
end Trail
end OAI.NumberTheory.Langlands.Near
