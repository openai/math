module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Good
public import OAI.NumberTheory.Langlands.Tensor.PoweringAPI
import OAI.NumberTheory.Langlands.Tensor.Modular.Boolean

/-! Menu cover criterion: proxies and powering prove Modular. -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical

open Filter Modular

variable {X Z β K : Type}

private theorem full_map [Nonempty X] {B : Format X β} (h : B.IsFull) (j : X → Z) :
    (B.map j).IsFull := by
  intro z a b
  obtain ⟨c,hc⟩ := h.code_onto fun x => B.key x (if j x = z then a else b)
  have he (x) : B.eqAt x c (if j x = z then a else b) :=
    (B.key_eq ..).mp (congrFun hc x)
  simp only [Format.map_eqAt]
  exact ⟨c,fun x hx => by simpa [hx] using he x,
    fun y hy x hx => by simpa [hx,hy] using he x⟩

private theorem map_pow (B : Format X β) (j : X → Z) (n : ℕ) :
    (B.map j).pow n = (B.pow n).map j := by
  ext; simp only [Format.map_eqAt,Format.pow_eqAt]
  exact ⟨fun h x e i => h i x e, fun h i x e => h x e i⟩

variable [Finite X] [Nonempty X] [Finite β] [Field K]
  {B : Format X β} {t : β → K} {w : ℝ}

private theorem Good.mul {n m : ℕ} {c h b}
    (k : Good w ((B.pow m).pow n) (tpow (tpow t m) n) c h b) :
    Good w (B.pow (n*m)) (tpow t (n*m)) c h b := by
  let f : Fin n × Fin m ≃ Fin (n*m) := finProdFinEquiv
  let e := (Equiv.arrowCongr f.symm (.refl β)).trans (Equiv.curry ..)
  obtain ⟨u,err,bits,price⟩ := k
  refine ⟨fun a => u (e a),fun a => ?_, fun a => bits _,fun p => ?_⟩
  · have eq : tpow t (n*m) a = tpow (tpow t m) n (e a) := by
      simp only [tpow,tpi,finprod_eq_prod_of_fintype]
      rw [← f.prod_comp (fun i => t (a i)), Fintype.prod_prod_type]
      rfl
    rw [eq]; exact err _
  · refine le_trans (le_of_eq (p.1.eval_equiv e ?_ (fun _ => rfl))) (price p)
    refine fun _ _ _ => ⟨fun h i => ?_,fun h i j => h (f (i,j))⟩
    obtain ⟨⟨r,s⟩,rfl⟩ := f.surjective i
    exact h r s

variable [NumberField K] [Finite Z] [Nonempty Z]
  {S : Stage K} {j : X → Z} {c : ℝ}

private theorem eventual_quadratic (x y : ℝ) :
    ∀ᶠ n : ℕ in atTop, x+y*n ≤ (n:ℝ)^2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (y+1)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)]
    with n hn hx
  nlinarith

private theorem eventual
    {σ : spectrum X K w → Price Z K}
    (hj : ∀ p, (σ p).Law .trivial ∧ (σ p).along j = p.1)
    (hw : 0 < w) (hc : 0 < c) {l a : ℝ} (hl : 0 ≤ l) (fl : Fits β l)
    (full : B.IsFull)
    {R : Test Z K} (rank : Modular (Test.mk (B.map j) t) R)
    (ha : 0 < a) {b b' : spectrum X K w → ℝ}
    (menu : Menu S σ a R b)
    (hb : ∀ p, b p + a*(c+l+6) + 1 ≤ b' p) :
    ∀ᶠ n : ℕ in atTop,
      Good w (B.pow n) (tpow t n) (-c*n) ((n:ℝ)^2) (fun p => b' p*n) := by
  obtain ⟨α,_,A,u,rfl,H⟩ := menu
  obtain ⟨h,P⟩ := H.proxy hj hw ha (c+l+6) (show 0 < 1/2 by norm_num)
  obtain ⟨r,hr,fit⟩ := exists_fits α
  obtain ⟨s,hs,emb⟩ := exists_fits (K →+* ℂ)
  obtain ⟨D,round⟩ := HeightProof.exists_round K
  obtain ⟨d,hd,d1,dw⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ w*d < 1/4 := by
    use min 1 (w⁻¹/5)
    refine ⟨by positivity,min_le_left ..,?_⟩
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right ..) hw.le) ?_
    rw [← mul_div_assoc,mul_inv_cancel₀ hw.ne']; norm_num
  filter_upwards [P, (relation rank).soft (c+3) (by positivity) d hd,
    slack_affine hd hr zero_le_one (Nat.card Z),
    slack (show (0:ℝ) < 3 by norm_num) (s+D+1),
    slack (show 2*d < 3 by linarith only [d1]) 3,
    eventual_quadratic (D+1) (2*(r+|h|) + (c+3) + 2*d),
    slack (show 2*w*d < 1/2 by linarith only [dw]) w]
    with n proxy rk bal loss prec bits price
  rw [map_pow,neg_mul] at rk
  have ph := mul_le_mul_of_nonneg_right (le_abs_self h) (Nat.cast_nonneg (α := ℝ) n)
  have pc : -(c+l+6)*n ≤ -((c+3)*n) - (l*n+s) - D - 1 := by linarith only [loss]
  have g := pay round (by positivity) (fit.pow n) (by positivity) (by positivity)
    (by positivity) pc ((fl.pow n).prod emb) (by positivity) bal
    (full_map (full.pow n) j)
    (fun i => (proxy i).imp fun _ k => k.mono ph le_rfl (fun _ => le_rfl)) rk
  refine g.mono (by linarith only [prec]) ?_ (fun p => ?_)
  · linarith only [bits]
  · linarith only [price,mul_le_mul_of_nonneg_right (hb p) (Nat.cast_nonneg (α := ℝ) n)]

variable {Y : Test X K}

private theorem Covered.frequently (hw : 0 < w) (full : B.IsFull)
    (h : Covered S w (Test.mk B t) Y) (hc : 0 < c) :
    ∃ᶠ n : ℕ in atTop,
      Good w (B.pow n) (tpow t n) (-c*n) ((n:ℝ)^2) (fun p => n * value p.1 Y) := by
  obtain ⟨l,hl,fit⟩ := exists_fits β
  obtain ⟨m,Z,_,_,j,R,σ,a,hm,rk,hj,ha,menu⟩ := h (c+l+6) (by positivity)
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [← Test.mk_pow,Test.relabel_mk] at rk
  have ev := eventual hj hw (show 0 < c*m by positivity) (by positivity)
    (fit.pow m) (full.pow m) rk ha menu (b' := fun p => m*value p.1 Y)
    (fun _ => by nlinarith only [m1, mul_le_mul_of_nonneg_left m1 ha.le])
  rw [frequently_atTop]
  intro i
  obtain ⟨n,hn,g⟩ := frequently_atTop.mp ev.frequently i
  have le := Nat.le_mul_of_pos_right n hm
  refine ⟨n*m,hn.trans le,g.mul.mono ?_
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast le) _) (fun _ => ?_)⟩ <;>
    rw [Nat.cast_mul] <;> exact le_of_eq (by ring)

omit [NumberField K] in
private theorem compare {D : Test X K}
    (hw : 0 < w) (h : ∀ p ∈ spectrum X K w, p D ≤ p Y)
    (p : Price X K) (hp : p ∈ spectrum X K 1) :
    p D ≤ p Y := by
  have k := h (p.scale w) ⟨hp.1.scale_trivial hw, by simp [Price.scale,hp.2]⟩
  unfold Price.scale at k
  rw [← inv_mul_price hw.ne' (p D), ← inv_mul_price hw.ne' (p Y)]
  exact mul_le_mul_of_nonneg_left k (WithBot.coe_nonneg.mpr (by positivity))

theorem Covered.modular_mk [PoweringAPI] (hw : 0 < w)
    (full : B.IsFull) (int : ∀ i, IsIntegral ℤ (t i)) (hy : Y ≠ 0)
    (h : Covered S w (Test.mk B t) Y) :
    Modular (Test.mk B t) Y := by
  refine PoweringAPI.powering full int hy fun c hc ε hε =>
    ⟨2,(h.frequently hw full hc).mono ?_⟩
  rintro n ⟨u,err,bits,price⟩
  refine ⟨u,err,bits,fun p hp => le_trans (compare hw (fun q hq => ?_) p hp)
    (le_add_of_nonneg_right (WithBot.coe_nonneg.mpr (by positivity)))⟩
  rw [price_eq hq.1 (pow_ne_zero n hy), value_pow hq.1 hy]
  exact price ⟨q,hq⟩

end OAI.NumberTheory.Langlands.Tensor.HeightProof
