module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Canvas
public import OAI.NumberTheory.Langlands.WeightMonodromy.WaveReady
public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev
public import OAI.NumberTheory.Langlands.DiscriminantBound
import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Crossing
import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.DualSupply
import OAI.ArithmeticGeometry.Langlands.Packing
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Calibrate tile depths
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open ArithmeticGeometry.Langlands Langlands

open Langlands.Tile Real _root_.NumberField Word _root_.Filter

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Stock F E K}
  {g h : AbsGal F} {v : FinPlace F} {n : ℕ}

private structure Seal (s : Stock F E K) (g h : AbsGal F) (v : FinPlace F)
    (n : ℕ) (x : 𝓞 E) : Prop where
  dot : redVec n (s.R.row h) ⬝ᵥ redVec n (s.R.col g) = s.c.red n x
  light : wick K s.k n (h*g⁻¹) = (v.q : Word K n)^s.k

private theorem pack (c : Codec E K) (x : 𝓞 E) :
    red n (c.emb x) = c.red n x :=
  red_val (c.int x)

private theorem seal_of {x : 𝓞 E}
    (sig : Signal s.R s.k n g h v)
    (hx : s.c.emb x = s.R.coeff v.aFrob) (ne : v.p ≠ resChar K) : Seal s g h v n x := by
  obtain ⟨-,a,A,B⟩ := sig
  constructor
  · rw [s.R.dot_red,A.coeff,s.R.coeff_comm,inv_mul_cancel_left,←hx,pack]
  · let L := lamp F K s.k
    change red n (L.coeff _) = _
    change L.Congr _ _ _ at B
    rw [B.coeff,L.coeff_comm,inv_mul_cancel_left]
    change red n (light K s.k _) = _
    rw [light_frob _ _ _ ne]
    simpa using pack (n:=n) s.c ((v.q : 𝓞 E)^s.k)

variable {x : 𝓞 E}

private theorem Seal.den (e : Seal s g h v n x) :
    (v.q : Word K n)^s.k *
      (redVec n (s.R.row h) ⬝ᵥ s.shift n g h) = s.c.red n x := by
  rw [Stock.shift,dotProduct_smul,smul_eq_mul,←e.light,←mul_assoc,←map_mul,
    show h*g⁻¹ * (g*h⁻¹) = 1 by group,map_one,one_mul,e.dot]

variable {p : Pace}

set_option backward.isDefEq.respectTransparency.types false in
private theorem Seal.cheap {num cyc : Stem p n s.C} (e : Seal s g h v n x)
    (hi : IsIntegral ℤ ((x : E) / (v.q:E)^s.k))
    (hx : house (x:E) * s.c.base^cyc.y ≤ s.c.base^num.y) :
    s.bill num cyc g h ≤ log (s.c.carryBound (4*s.c.C)) := by
  let y : 𝓞 E := ⟨_,hi⟩
  let q := v.q^s.k
  have pos : (v.q : E)^s.k ≠ 0 := pow_ne_zero _ (by exact_mod_cast v.q_pos.ne')
  have eq : (q:E) * y = x := by simp [y,q,mul_div_cancel₀ _ pos]
  have eq' : (v.q:𝓞 E)^s.k * y = x := by
    ext; simpa [q] using eq
  have hy : house (y:E) ≤ house (x:E) := by
    rw [←eq,house_nat_mul]
    exact le_mul_of_one_le_left (house_nonneg _) (by exact_mod_cast pow_pos v.q_pos s.k)
  have tariff := tariff_upper s.c cyc.yn num.yn y
    ((mul_le_mul_of_nonneg_right hy (pow_nonneg (by have := s.c.one_lt_base; linarith) _)).trans hx)
  have unit : IsUnit ((v.q:Word K n)^s.k) := by
    rw [←e.light]
    exact (Group.isUnit _).map _
  have z : redVec n (s.R.row h) ⬝ᵥ s.shift n g h = s.c.red n y := by
    apply unit.mul_right_inj.mp
    rw [e.den, ←eq',map_mul,map_pow,map_natCast]
  rw [Stock.bill,z]
  exact tariff

private structure Tuned (s : Stock F E K) (v : FinPlace F) (d : ℕ)
    (x : 𝓞 E) : Prop where
  eq : s.c.emb x = s.R.coeff v.aFrob
  ne : v.p ≠ resChar K
  sign : s.P v ↔ IsIntegral ℤ ((x:E) / (v.q:E)^s.k)
  arch : house (x:E) ≤ s.c.base^d
  pow : (v.q:ℝ)^s.k ≤ s.c.base^d
  prime : (v.q:ℝ) ≤ s.c.base^d

private theorem put
    (showers : Showers s.R s.k s.P p n)
    {D d : ℕ} (le : d ≤ D) (long : D*7 ≤ n)
    (wide : 4 ≤ s.c.base^D) (tall : s.c.C ≤ s.c.base^D)
    (cost : (n:ℝ) ≤ s.C*p.T) (tick : (d:ℝ) ≤ s.C*p.t)
    (fee : log (s.c.carryBound (4*s.c.C)) ≤ s.C)
    (toll : log (s.c.carryBound 1) ≤ s.C)
    (tune : ∀ v : FinPlace F, v.q = v.p.val → p.t ≤ log v.q →
      log v.q ≤ 3*p.t → ∃ x, Tuned s v d x)
    (tune' : ∀ v : FinPlace F, v.q = v.p.val → p.T ≤ log v.q →
      log v.q ≤ p.T+2 → ∃ x, Tuned s v D x) :
    ∃ r : Canvas s, r.p = p := by
  let num : Stem p n s.C := ⟨D+D,D+D+d,by omega,by omega,by simpa using tick⟩
  let cyc : Stem p n s.C := ⟨D,D+d,by omega,by omega,by simpa using tick⟩
  have base := s.c.one_lt_base
  have pos : 0 < s.c.base := by linarith
  have pay {i j : ℕ} {a : ℝ} (ha : a ≤ s.c.base^j) :
      a * s.c.base^i ≤ s.c.base^(i+j) := by
    rw [mul_comm,pow_add]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  refine ⟨{
    p, n, showers, cost, num, cyc
    le := by dsimp [cyc,num]; omega
    okNum := ?_
    okCyc := ?_
    cheap := ?_
    dear := ?_
  }, rfl⟩
  · rintro g h ⟨v,sig,lo,hi⟩
    obtain ⟨x,t⟩ := tune v sig.1 lo hi
    exact ⟨x,(seal_of (s:=s) sig t.eq t.ne).dot,pay t.arch⟩
  · rintro g h ⟨v,sig,lo,hi⟩
    obtain ⟨x,t⟩ := tune v sig.1 lo hi
    refine ⟨↑(v.q^s.k : ℕ), ?_,pay (j:=d) ?_⟩
    · rw [Rows.dot_red,map_natCast,Nat.cast_pow]
      exact (seal_of (s:=s) sig t.eq t.ne).light
    · have hh := house_nat_mul (1:E) (v.q^s.k)
      rw [mul_one,show house (1:E) = 1 by simp [house],mul_one] at hh
      rw [show ∀ a : ℕ, ((a:𝓞 E):E) = a by simp,hh,Nat.cast_pow]
      exact t.pow
  · rintro g h ⟨v,sig,lo,hi,z⟩
    obtain ⟨x,t⟩ := tune' v sig.1 lo hi
    refine ((seal_of (s:=s) sig t.eq t.ne).cheap (t.sign.mp z) ?_).trans fee
    rw [show num.y = cyc.y + D by dsimp [num,cyc]; omega]
    exact pay t.arch
  · rintro g h ⟨v,sig,lo,hi,z⟩
    obtain ⟨x,t⟩ := tune' v sig.1 lo hi
    refine (sub_le_sub lo toll).trans (tariff_lower s.c cyc.yn num.yn
      (sig.1.symm ▸ v.p.property)
      (t.prime.trans (pow_le_pow_right₀ base.le cyc.xy))
      x (t.sign.not.mp z) ?_ _ (seal_of (s:=s) sig t.eq t.ne).den)
    let M := s.c.base^D
    have hm : 1 ≤ M := by unfold M; linarith
    have hn : s.c.base^num.y ≤ M^3 := by
      unfold M
      rw [←pow_mul]
      exact pow_le_pow_right₀ base.le (by dsimp [num]; omega)
    have cp := s.c.C_pos
    calc
      _ ≤ 2*(M*M + M*(2*M*M^3)) := by
        gcongr
        · exact t.arch
        · exact t.prime
        · exact t.pow
      _ ≤ 6*M^5 := by linarith [pow_le_pow_right₀ hm (by decide : 2 ≤ 5)]
      _ < M^2*M^5 := by
        have : 6 < M^2 := by unfold M; nlinarith only [wide]
        gcongr
      _ = M^7 := by ring
      _ ≤ _ := by unfold M; rw [←pow_mul]; exact pow_le_pow_right₀ base.le long

private theorem tuned {X B : ℝ} {d : ℕ}
    (hb : 1 ≤ B) (hk : (s.k:ℝ) ≤ B)
    (tick : 3*B / log s.c.base * X ≤ d)
    (hi : log v.q ≤ 3*X)
    (eq : s.c.emb x = s.R.coeff v.aFrob)
    (ne : v.p ≠ resChar K)
    (sign : s.P v ↔ IsIntegral ℤ ((x:E) / (v.q:E)^s.k))
    (arch : house (x:E) ≤ (v.q:ℝ)^B) : Tuned s v d x := by
  have qo : (1:ℝ) < v.q := by exact_mod_cast v.one_lt_q
  have base := s.c.one_lt_base
  have qb : (v.q:ℝ)^B ≤ s.c.base^d := by
    rw [rpow_def_of_pos (by positivity), ←le_log_iff_exp_le (by positivity), log_pow]
    rw [div_mul_eq_mul_div, div_le_iff₀ (log_pos base)] at tick
    nlinarith
  refine ⟨eq,ne,sign,arch.trans qb, ?_, ?_⟩
  · rw [←rpow_natCast]
    exact (rpow_le_rpow_of_exponent_le qo.le hk).trans qb
  · simpa using (rpow_le_rpow_of_exponent_le qo.le hb).trans qb

private theorem canvas {B : ℝ} (hb : 1 ≤ B) (hk : (s.k:ℝ) ≤ B)
    (cost : 7*(3*B / log s.c.base + 1)+1 ≤ s.C)
    (fee : log (s.c.carryBound (4*s.c.C)) ≤ s.C)
    (toll : log (s.c.carryBound 1) ≤ s.C)
    (samples : ∀ᶠ v in degreeOne F, ∃ x : 𝓞 E,
      s.c.emb x = s.R.coeff v.aFrob ∧
      (s.P v ↔ IsIntegral ℤ ((x:E) / (v.q:E)^s.k)) ∧
      house (x:E) ≤ (v.q:ℝ)^B)
    {p : ℕ → Pace} (r : Rush p)
    (start : ∀ {C : ℝ}, 0 < C →
      ∀ᶠ j in U.f, Showers s.R s.k s.P (p j) ⌈C*(p j).T⌉₊) :
    Nonempty (Lab s) := by
  let A := 3*B / log s.c.base
  have base := s.c.one_lt_base
  have pos : 0 < A := div_pos (by positivity) (log_pos base)
  have big (z : ℝ) : ∀ᶠ j in U.f, z ≤ s.c.base^⌈A*(p j).T⌉₊ := by
    growth [base,pos,r.T]
  have vp : ∀ᶠ v in degreeOne F, v.p ≠ resChar K :=
    ((toPrimes F).eventually (show ∀ᶠ p in cofinite, p ≠ resChar K by
      simp [eventually_cofinite])).degreeOne
  have ht : Tendsto (fun j => (p j).t) U.f atTop := by
    rw [tendsto_atTop]; intro x; growth [r.t]
  suffices he : ∀ᶠ j in U.f, ∃ c : Canvas s, c.p = p j by
    obtain ⟨q,rq,hq⟩ := r.refocus (P:=fun p => ∃ c : Canvas s, c.p = p) he
    choose c e using hq
    exact ⟨⟨c,by simpa only [e]⟩⟩
  have ceil (x y : ℝ) (hx : 0 < x) (hy : 1 ≤ y) :
      (⌈x*y⌉₊:ℝ) ≤ (x+1)*y :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  filter_upwards [ht.eventually (late (vp.and samples)),big 4,big s.c.C,
    start (C:=7*(A+1)) (by positivity)] with j hs wide tall start
  have small : 1 ≤ (p j).t := by linarith [start.1.t]
  have le : (p j).t ≤ (p j).T := by linarith [start.1.T]
  have large := small.trans le
  change 7*(A+1)+1 ≤ s.C at cost
  refine put (d:=⌈A*(p j).t⌉₊) start (Nat.ceil_mono (by gcongr)) ?_ wide tall
    ((ceil _ _ (by positivity) large).trans (by gcongr))
    ((ceil _ _ pos small).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
    fee toll ?_ ?_
  · rw [← Nat.cast_le (α:=ℝ),Nat.cast_mul,Nat.cast_ofNat]
    refine le_trans ?_ (Nat.le_ceil _)
    linarith [ceil A _ pos large]
  · intro v deg lo hi
    obtain ⟨ne,x,eq,sign,arch⟩ := hs v deg lo
    exact ⟨x,tuned hb hk (Nat.le_ceil _) hi eq ne sign arch⟩
  · intro v deg lo hi
    obtain ⟨ne,x,eq,sign,arch⟩ := hs v deg (le.trans lo)
    exact ⟨x,tuned (X:=(p j).T) hb hk (Nat.le_ceil _) (by linarith) eq ne sign arch⟩

public theorem deep_of_empty [WaveReady] [PNT.Chebotarev] [PNT.DiscBound]
    (no : ∀ {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
      [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      {s : Stock F E K}, Lab s → False) : DeepAPI := by
  constructor
  intro F E _ _ _ _ u R x H a k paint _
  by_contra bad
  obtain ⟨p,r,start⟩ := crossings k paint.stable paint.normal paint.finite
    (paint.supported.mono fun v hv hn => by simp [hv hn,Positive,isIntegral_zero]) bad
  obtain ⟨c,emb⟩ := Codec.exists_codec (algebraMap E u.Comp) u.toPlace.denseRange
  obtain ⟨D,-,g⟩ := paint.growth
  let B := max D (max 1 (k : ℝ))
  let s : Stock F E u.Comp :=
    ⟨R,k,c,Positive k x,max (7*(3*B/log c.base+1)+1)
      (max (log (c.carryBound (4*c.C))) (log (c.carryBound 1)))⟩
  refine (canvas (s:=s) (B:=B) (le_max_of_le_right (le_max_left ..))
    (le_max_of_le_right (le_max_right ..)) (le_max_left ..)
    (le_max_of_le_right (le_max_left ..)) (le_max_of_le_right (le_max_right ..)) ?_
    r start).elim no
  filter_upwards [g,eventually_degreeOne] with v hv deg
  refine ⟨x v, emb.symm ▸ hv.1, ?_, hv.2.trans (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast v.q_pos) (le_max_left ..))⟩
  rw [deg]
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
