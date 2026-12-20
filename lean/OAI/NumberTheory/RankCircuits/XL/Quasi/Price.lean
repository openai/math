module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Quad
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Gauge

/-!
# Pricing integral series
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open PowerSeries

def Growth (f : ZSer) (d : ℕ) : Prop :=
  ∀ n, |coeff n f| ≤ ((n:ℤ)+2)^d

namespace Growth

variable {x y : ZSer} {d e : ℕ}

lemma mono (h : Growth x d) (hle : d ≤ e) : Growth x e :=
  fun n => (h n).trans (pow_le_pow_right₀ (by omega) hle)

lemma one : Growth 1 0 := fun n => by cases n <;> simp [coeff_one]

lemma sub (hx : Growth x d) (hy : Growth y d) : Growth (x-y) (d+1) := by
  intro n
  rw [map_sub, pow_succ]
  refine (abs_sub _ _).trans ((add_le_add (hx n) (hy n)).trans ?_)
  rw [← mul_two]
  gcongr
  omega

lemma mul (hx : Growth x d) (hy : Growth y e) :
    Growth (x*y) (d+e+1) := by
  intro n
  rw [coeff_mul, pow_succ']
  refine (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_card_nsmul _ _ (((n:ℤ)+2)^(d+e)) ?_).trans ?_)
  · intro z hz
    have := Finset.mem_antidiagonal.mp hz
    rw [abs_mul]
    refine (mul_le_mul (hx _) (hy _) (abs_nonneg _) (by positivity)).trans
      (show _ ≤ ((n:ℤ)+2)^(d+e) from ?_)
    rw [pow_add]
    gcongr <;> omega
  · rw [nsmul_eq_mul, Finset.Nat.card_antidiagonal]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

lemma sum {ι : Type} {s : Finset ι} (hs : s.card ≤ 2^d) (f : ι → ZSer)
    (h : ∀ i ∈ s, Growth (f i) e) :
    Growth (∑ i ∈ s, f i) (e+d) := by
  intro n
  rw [map_sum, add_comm e, pow_add]
  refine (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_card_nsmul _ _ _ (fun i hi => h i hi n)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((show (s.card:ℤ) ≤ 2^d by exact_mod_cast hs).trans
    (pow_le_pow_left₀ (by omega) (by omega) d)) (by positivity)

lemma smul {c : ℤ} (h : Growth x e) (hc : |c| ≤ 2^d) :
    Growth (c • x) (e+d) := by
  intro n
  rw [map_zsmul, zsmul_eq_mul, Int.cast_id, abs_mul, add_comm e, pow_add]
  exact mul_le_mul (hc.trans (pow_le_pow_left₀ (by omega) (by omega) d))
    (h _) (abs_nonneg _) (by positivity)

end Growth

namespace Gauge

variable (g : Gauge)

def wrap (w : ℕ) : ZSer →+ Tube :=
  (g.scale w).toAddMonoidHom.comp
    ((expand g.L g.hL).toRingHom.comp castS).toAddMonoidHom

lemma wrap_mul (v w : ℕ) (x y : ZSer) :
    g.wrap (v+w) (x*y) = g.wrap v x * g.wrap w y := by
  change g.scale _ (expand _ g.hL (castS (x*y))) = _
  rw [map_mul,map_mul,scale_mul]; rfl

lemma wrap_integral (w : ℕ) (x : ZSer) : g.wrap w x ∈ g.ideal 0 := by
  intro i n
  change coeff _ (g.scale _ (expand _ g.hL (castS x)) _) ∈ _
  rw [scale_apply,map_smul,coeff_expand]
  split
  · rw [coeff_castS]
    simpa using g.ball_int ((g.u i : ℤ)^w * coeff (n/g.L) x)
  · simp

def probe (i n : ℕ) : Tube →ₗ[ℂ] ℂ :=
  (coeff (g.L*n)).comp (LinearMap.proj i)

lemma probe_wrap (w : ℕ) (x : ZSer) (i n : ℕ) :
    g.probe i n (g.wrap w x) = (g.u i : ℂ)^w * ↑(coeff n x) := by
  change coeff _ (g.scale _ (expand _ g.hL (castS x)) _) = _
  rw [scale_apply,map_smul,coeff_expand_mul,coeff_castS,smul_eq_mul]

structure Price (w : ℕ) (x : ZSer) (d : ℕ) : Prop where
  le : w ≤ d
  growth : Growth x d
  mem : g.wrap w x ∈ g.budget d

namespace Price

variable {g} {v w d e : ℕ} {x y : ZSer}

lemma of_qm (h : w ≤ d) (hx : Growth x d)
    (hm : expand g.L g.hL (castS x) ∈ qm g.N w) :
    g.Price w x d :=
  ⟨h, hx, budget_mem (g.wrap_integral _ _) (scale_mem hm h)⟩

lemma one (g : Gauge) : g.Price 0 1 0 :=
  of_qm le_rfl .one (by rw [map_one, map_one]; exact qm_one _)

lemma mono (h : g.Price w x d) (hle : d ≤ e) : g.Price w x e :=
  ⟨h.le.trans hle, h.growth.mono hle, budget_mono hle h.mem⟩

lemma mul (hx : g.Price v x d) (hy : g.Price w y e) :
    g.Price (v+w) (x*y) (d+e+1) :=
  ⟨Nat.le_succ_of_le (Nat.add_le_add hx.le hy.le), hx.growth.mul hy.growth, by
    rw [wrap_mul]
    exact budget_mono (Nat.le_succ _) (budget_mul hx.mem hy.mem)⟩

lemma pow (h : g.Price w x d) (n : ℕ) :
    g.Price (w*n) (x^n) ((d+1)*n) := by
  induction n with
  | zero => simpa using one g
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ, Nat.mul_succ, ← add_assoc]
    exact ih.mul h

lemma smul {c : ℤ} (h : g.Price w x d) (hc : |c| ≤ 2^e) :
    g.Price w ((c:ZSer) * x) (d+e) := by
  rw [← zsmul_eq_mul]
  exact ⟨Nat.le_add_right_of_le h.le, h.growth.smul hc, by
    rw [map_zsmul]
    exact budget_mono (Nat.le_add_right ..) ((g.budget d).zsmul_mem h.mem c)⟩

lemma sum {α : Type} {s : Finset α} (hs : s.card ≤ 2^e) (f : α → ZSer) (hle : w ≤ d)
    (h : ∀ i ∈ s, g.Price w (f i) d) :
    g.Price w (∑ i ∈ s, f i) (d+e) :=
  ⟨Nat.le_add_right_of_le hle, .sum hs f (fun i hi => (h i hi).growth), by
    rw [map_sum]
    exact budget_mono (Nat.le_add_right ..) (sum_mem fun i hi => (h i hi).mem)⟩

end Price

open _root_.OAI.NumberTheory.RankCircuits.XL.Quasi.Frame

structure Anchor (d : ℕ) : Prop where
  first : g.Price 2 anomaly d
  second : g.Price 12 tower d
  third : g.Price 12 disc d

variable {g} {d e v k : ℕ} {f : ZSer}

lemma Anchor.mono (h : g.Anchor d) (hle : d ≤ e) : g.Anchor e :=
  ⟨h.first.mono hle,h.second.mono hle,h.third.mono hle⟩

end Gauge

def cube (k : ℕ) : Finset Quad :=
  let s := Finset.range k
  (s ×ˢ s ×ˢ s ×ˢ s).map
    ⟨fun (a,b,c,d) => ⟨a,b,c,d⟩,by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩; simp⟩

lemma card_cube (k : ℕ) : (cube k).card = k^4 := by simp [cube]; ring

lemma cube_lt {k : ℕ} {x : Quad} (h : x ∈ cube k) :
    x.i < k ∧ x.j < k ∧ x.k < k ∧ x.l < k := by
  obtain ⟨⟨a,b,c,d⟩,hh,rfl⟩ := Finset.mem_map.mp h
  simpa using hh

namespace Gauge

lemma term_price {g : Gauge} {d v k : ℕ} (ha : g.Anchor d) {f : ZSer}
    (hf : g.Price v f d) {x : Quad} (hx : x ∈ cube k) :
    g.Price (x.wt v) (x.term f) (4 * ((d+1)*k + 1)) := by
  refine ((((ha.first.pow x.i).mul (ha.second.pow x.j)).mul (ha.third.pow x.k)).mul
    (hf.pow x.l)).mono ?_
  obtain ⟨a,b,c,e⟩ := cube_lt hx
  have := Nat.mul_le_mul_left (d+1) a.le
  have := Nat.mul_le_mul_left (d+1) b.le
  have := Nat.mul_le_mul_left (d+1) c.le
  have := Nat.mul_le_mul_left (d+1) e.le
  omega

end Gauge
end OAI.NumberTheory.RankCircuits.XL.Quasi
