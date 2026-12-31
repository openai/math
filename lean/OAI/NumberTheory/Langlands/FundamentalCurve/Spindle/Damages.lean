module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.AdCost
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Stack

/-!
# Penalty algebra
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped NNReal

namespace Damages

def jaws {L : Type*} (x y : L) (m : ℝ≥0) : CutTilt L := [(m,x),(m,y)]

def reach (m : ℝ≥0) (p : ℝ) := |p| + ((m : ℝ) + m)

lemma reach_nonneg (m p) : 0 ≤ reach m p := by unfold reach; positivity

/-- Total budget for horizontal comparison. -/
def budget (a B T W e Z r : ℝ) (m : ℝ≥0) (p : ℝ) :=
  (a * W - e) / B +
  8 / T * (a^2 * (4 * W + 6 * B^2 * Z) - 2*a*e) +
  (Z * reach m p ^ 2 - m * r)/B

open Office Var

variable {L : Type} [CompleteLattice L] [Ranked L]
variable (b : Pin.Bench L) (u : Office L) (v : Office L)

lemma gain_jaw (hu : u.d = b.h) (hr : v.reg = b.reg) (hv : ∀ x, v.reg x → v.d x = b.h x)
    (m : ℝ≥0) (x y : L) (p : ℝ) (w : L) :
    b.gain (fun _ : Fin 2 => m) ![x,y] p w =
      u.obj (jaws x y m) p w - v.call (jaws x y m) p := by
  have cb (z) : b.charged (fun _ : Fin 2 => m) ![x,y] z =
      b.h z + (jaws x y m).bonus z := by simp [Pin.Bench.charged,jaws,Fin.sum_univ_two]
  rw [Pin.Bench.gain,cb,obj,hu,call,← hr]
  simp [rawProfit,cb]
  congr 1; funext z; rw [hv _ z.property]

lemma exchange (hu : u.Live) (hv : v.Live) (K : L → Prop)
    (same : ∀ J : CutTilt L, J.Uses K → ∀ t, u.call J t = v.call J t)
    {J : CutTilt L} (hJ : J.Uses K) (t : ℝ) {c} (hc : K c) {P : ℝ} (hp : 0 ≤ P)
    {x} (hx : u.reg x) {ε : ℝ} (he : 0 < ε) :
    ∃ y, v.reg y ∧ u.obj J t x - P * rdist x c ≤ v.obj J t y - P * rdist y c + ε := by
  let J' : CutTilt L := ((⟨_,add_nonneg hp hp⟩ : ℝ≥0),c)::J
  have eq (a : Office L) z : a.obj J t z - P * rdist z c = a.obj J' (t+P) z - P * rk c := by
    simp [rdist,gap,obj,J', inf_comm c z]
    change _ = _ + ((P+P) * _ + _) - _ - _
    ring
  have h := hu.le_call J' (t+P) hx
  rw [same J' (by simp [J',hc,hJ])] at h
  obtain ⟨y,k,f⟩ := hv.near J' (t+P) he
  refine ⟨y,k,?_⟩
  rw [eq,eq]
  linear_combination h + f

omit [Ranked L] in
lemma live (h : u.Raw) : u.Live := ⟨h.bot,h.bounded⟩

section
variable {a B T W e z r : ℝ} {m : ℝ≥0} {p : ℝ}

lemma waste {e' : ℝ} (h : e ≤ e') (ha : 0 < a) (hb : 0 < B) (ht : 0 < T) :
    budget a B T W e' z r m p ≤ budget a B T W e z r m p := by
  unfold budget
  gcongr

open Filter Topology

lemma affordable {x y : ℝ}
    (h : ∀ B T, 0 < B → 0 < T → x ≤ y + budget a B T 0 0 z r m p) : x ≤ y := by
  have j B (hb : 0 < B) : x ≤ y + (z * reach m p ^ 2 - m * r)/B := by
    refine ge_of_tendsto ?_ ((eventually_gt_atTop 0).mono (fun T ht => h B T hb ht))
    unfold budget
    have u : Tendsto (fun T : ℝ => 8 / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    convert tendsto_const_nhds.add
      ((tendsto_const_nhds.add (u.mul_const _)).add tendsto_const_nhds) using 2
    simp
  refine ge_of_tendsto ?_ ((eventually_gt_atTop 0).mono j)
  simpa using (tendsto_const_nhds (x := y)).add
    ((tendsto_const_nhds (x := z * reach m p ^ 2 - m * r)).div_atTop (tendsto_id (x := _)))

lemma moves {ι : Type*} {F : Filter ι} {w d s : ι → ℝ}
    (hw : Tendsto w F (𝓝 W)) (hd : Tendsto d F (𝓝 e)) (hs : Tendsto s F (𝓝 r)) :
    Tendsto (fun i => budget a B T (w i) (d i) z (s i) m p)
      F (𝓝 (budget a B T W e z r m p)) := by
  refine (((((hw.const_mul _).sub hd).div_const B).add
    (((((hw.const_mul _).add_const _).const_mul _).sub (hd.const_mul _)).const_mul _)).add
    (((hs.const_mul _).const_sub _).div_const _))

end

end Damages

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
