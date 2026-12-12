module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.HeightClear
public import OAI.NumberTheory.Transcendence.MumfordTate.B.HeightArch

/-!
# Height estimate at all places
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open Curves RCost L Deep
open scoped Matrix Kronecker Polynomial PowerSeries

variable {T F U Sh : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  [Fintype U] [DecidableEq U] [Fintype Sh] [DecidableEq Sh]
  {C : Core T F} {p m l : ℕ} [Fact p.Prime] {s t : Shape}

namespace Plan

open Filter ArchProbe

lemma length_control (t : Tape ℂ) (ht : ∀ i, 0 < t.size i) :
    ∃ K : ℕ, ∀ m j, j ≤ t.depth → m ≤ t.len m j ∧ t.len m j ≤ K*m := by
  obtain ⟨k,h⟩ := Finite.exists_le (fun i : Fin t.depth => t.size i.val)
  refine ⟨k+1, fun m j hj => ?_⟩
  cases j with
  | zero => exact ⟨le_rfl, Nat.le_mul_of_pos_left _ (by omega)⟩
  | succ j => exact ⟨Nat.le_mul_of_pos_left _ (ht j),
      Nat.mul_le_mul_right _ ((h ⟨j,hj⟩).trans (Nat.le_succ _))⟩

def env (B : ℝ) (m : ℕ) := Real.exp (B*m)

lemma env_eventually {B : ℝ} (hb : 1 ≤ B) (a : ℝ) :
    ∀ᶠ m : ℕ in atTop, a ≤ env B m :=
  (Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (zero_lt_one.trans_le hb))).eventually
    (eventually_ge_atTop a)

lemma env_mono {A B : ℝ} (h : A ≤ B) (m : ℕ) : env A m ≤ env B m :=
  Real.exp_le_exp.mpr (by gcongr)

lemma pow_control {K j : ℕ} {x B : ℝ} (hx : 0 ≤ x) (hb : x*K ≤ B)
    (hj : j ≤ K*m) :
    x^j ≤ env B m := by
  calc
    _ ≤ (Real.exp x)^j := pow_le_pow_left₀ hx (by linarith [Real.add_one_le_exp x]) _
    _ ≤ (Real.exp x)^(K*m) := pow_le_pow_right₀ (Real.one_le_exp hx) hj
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, mul_comm _ x, Nat.cast_mul, ← mul_assoc]
      exact env_mono hb _

variable (P : Plan T F U) (k : ℕ)

structure Stats (C : Core T F) (G B : ℝ) (m : ℕ) : Prop where
  terms : P.terms k ≤ env B m
  row (i) : i ≤ P.len → Fintype.card (P.row k (P.flat k) i) ≤ env B m
  mem (i) : i ≤ P.len → Fintype.card (Mem T F k i) ≤ env B m
  run (i) : i < P.len → ∀ y x (n : Fin (P.terms k)),
    RunBound C P.W G (P.panel k i y x) (P.depth k) n (env B m)

omit [DecidableEq U] in
lemma stats (C : Core T F) (G B : ℝ) (hb : 1 ≤ B) :
    ∀ᶠ m in atTop, P.Stats k C G B m := by
  have a (i : Fin (P.len+1)) :=
    (env_eventually hb (Fintype.card (P.row k (P.flat k) i.val))).and
      (env_eventually hb (Fintype.card (Mem T F k i.val)))
  have b : ∀ᶠ m in atTop, ∀ (i : Fin P.len) y x (n : Fin (P.terms k)),
      RunBound C P.W G (P.panel k i.val y x) (P.depth k) n (env B m) := by
    simp only [eventually_all]
    intro i y x n
    obtain ⟨b,h⟩ := exists_runBound C P.W G (P.panel k i y x) (P.depth k) n
    exact (env_eventually hb b).mono fun _ hb j k d hd => (h j k d hd).trans hb
  filter_upwards [env_eventually hb (P.terms k), eventually_all.mpr a, b]
    with m hm ha hb
  exact ⟨hm, fun i hi => (ha ⟨i,Nat.lt_succ_iff.mpr hi⟩).1,
    fun i hi => (ha ⟨i,Nat.lt_succ_iff.mpr hi⟩).2,
    fun i hi => hb ⟨i,hi⟩⟩

omit [DecidableEq U] in
lemma cusp_arch
    {G B : ℝ} (st : P.Stats k C G B m)
    (hg : G ≤ B) (hp : p ≤ B)
    {K : ℕ} (hK : ((C.a:ℝ)/2)⁻¹ * K ≤ B)
    {tag : Tag C p m} {fr : tag.A.Frame Sh} {e : Sh ≃ C.Sheet tag.A} {X}
    (fair : tag.Fair G)
    (whole : Whole tag.mark fr e X)
    {i : ℕ} (hi : i < P.len)
    {v : P.row k (P.flat k) (i+1) → tag.A} {u : P.row k (P.flat k) i → tag.A}
    (hv : Short p (B*m) v) (hu : Short p (B*m) u)
    (r y x j) (hj : j ≤ K*m) :
    ‖((PowerSeries.coeff j (read fr v u (P.raws k tag fr r i) y x) : ℚ) : ℂ)‖ ≤
      env (8*B) m := by
  rw [P.read_eq k tag fr r hi, map_sum, Rat.cast_sum]
  have ep : 0 ≤ env B m := (Real.exp_pos _).le
  have a := (half_pos C.pos_real)
  refine (ArchProbe.sum_bound (a := env B m ^ 7) ?_).trans ?_
  · intro z
    apply (ArchProbe.response_bound P.W _ _ tag fr whole z fair (st.run i hi y x r)
      hv hu j).trans
    rw [div_eq_mul_inv, ← inv_pow]
    have e7 (b : ℝ) : b^7 = b*(b*(b*(b*(b*b))))*b := by ring
    rw [e7]
    unfold env
    gcongr
    · exact fair.size.trans (env_mono hg m)
    · exact st.row _ hi
    · exact st.row _ hi.le
    · exact pow_control (by positivity) hK hj
  · rw [ZMod.card, Nat.cast_pow]
    apply (mul_le_mul_of_nonneg_right
      (pow_control (m := m) (B := B) (K := 1) (by positivity) (by simpa) (by simp))
      (by positivity)).trans
    rw [← pow_succ', env, env, ← Real.exp_nat_mul]
    norm_num [mul_assoc]

omit [DecidableEq T] [DecidableEq F] [DecidableEq U] in
lemma pool_bound (hd : Fintype.card T = Fintype.card U + 2) (hk : 0 < k)
    (idle : ℕ) (i : ℕ) (hi : i ≤ P.len) :
    (m:ℝ) * (idle*k) * Fintype.card (P.row k (P.flat k) i) * Fintype.card (Mem T F k i)
      ≤ P.pool k m idle := by
  unfold pool
  rw [← mul_assoc (m:ℝ), mul_comm (m:ℝ) idle, mul_assoc ((idle:ℝ)*m),
    mul_assoc ((idle:ℝ)*m), mul_assoc ((idle:ℝ)*m)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast P.budget hk hi hd

end Plan

open Plan Filter

theorem HeightEstimate.assemblyStep [MatricesTheorem] [Cover.SpectralKit] :
    HeightEstimate := by
  constructor
  intro T F U _ _ _ _ _ _ C p _ P hd flavor dec vertical bad hbad G hG tape ht ρ hρ
  obtain ⟨K,hK⟩ := length_control tape ht
  obtain ⟨A,hA,ha⟩ := vertical bad hbad G ρ hρ
  obtain ⟨B,hg,hp,hz,hb⟩ : ∃ B, G ≤ B ∧ p ≤ B ∧ ((C.a:ℝ)/2)⁻¹*K ≤ B ∧ A*K ≤ B := by
    exact ⟨max (max G p) (max (((C.a:ℝ)/2)⁻¹*K) (A*K)),
      le_max_of_le_left (le_max_left ..), le_max_of_le_left (le_max_right ..),
      le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..)⟩
  have hB : 1 ≤ B := (by norm_num : (1:ℝ) ≤ 2).trans (hG.trans hg)
  have h8 : B ≤ 8*B := le_mul_of_one_le_left (zero_le_one.trans hB) (by norm_num)
  refine ⟨8*B, hB.trans h8, ?_⟩
  intro k _ hk c _
  obtain ⟨d,ne,cl⟩ := P.cleans k dec c
  filter_upwards [P.stats k C G B hB, env_eventually hB d,
    eventually_all.mpr (fun i : Fin (P.len+1) =>
      (ha (P.depth k) _ _ ((P.shape k i).shift F U) c).and
        (ha (P.depth k) _ _ ((P.shape k i).shift F U).dual c))]
    with m st dle hm
  intro N tag g pack Sh _ _ fr e X whole idle hidle
  have hd' := cl tag fr g pack.fair pack.traces pack.cancels
  have env := env_mono h8 m
  have height (j) (hj : j ≤ tape.depth) : A * (tape.len m j : ℝ) ≤ B*m :=
    calc
      _ ≤ A * (K*m) := mul_le_mul_of_nonneg_left
        (by exact_mod_cast (hK m j hj).2) (zero_le_one.trans hA)
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  refine ⟨d, P.pr k g (B*m), P.du k g (B*m),
    fun i hi => (st.row i hi).trans env, fun i hi => (st.mem i hi).trans env,
    (pack.fair.size.trans (env_mono hg m)).trans env, st.terms.trans env, ?_, ?_, ?_,
    Nat.pos_of_ne_zero ne, dle.trans env,
    fun _ hv hu j => hd'.pair hv hu j, ?_⟩
  · intro i hi
    rw [hidle, Nat.cast_mul]
    exact P.pool_bound k hd hk idle i hi
  · intro i j hi hj
    exact many_primal ((hm ⟨i,by omega⟩).1 _ pack.fair.regular pack.model pack.fair.size g
      pack.flavored pack.bounds _ (hK m j hj).1) (height j hj) (by gcongr)
  · intro i j hi hj
    exact many_dual ((hm ⟨i,by omega⟩).2 _ pack.fair.regular pack.model pack.fair.size g
      pack.flavored pack.bounds _ (hK m j hj).1) (height j hj) (by gcongr)
  · intro i v u hi hv hu r y x j hj
    exact ⟨hd'.cusp hi hv hu r y x j, P.cusp_arch k st hg hp hz pack.fair whole hi
      hv.toShort hu.toShort r y x j (hj.le.trans (hK m _ le_rfl).2)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.B
