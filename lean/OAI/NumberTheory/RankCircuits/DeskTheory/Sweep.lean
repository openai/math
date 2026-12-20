module

public import OAI.NumberTheory.RankCircuits.Analytic.PNT

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


namespace Sweep

open Filter

def Hits (p x ε : ℝ) := ∃ z : ℤ, |x - z*p| ≤ ε

lemma Hits.add {p x y a b : ℝ} (h : Hits p x a) (k : Hits p y b) :
    Hits p (x+y) (a+b) := by
  obtain ⟨z,h⟩ := h
  obtain ⟨w,k⟩ := k
  refine ⟨z+w, ?_⟩
  rw [Int.cast_add, add_mul,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add h k)

lemma Hits.small {p x ε : ℝ} (h : |x| ≤ ε) : Hits p x ε :=
  ⟨0,by simpa⟩

lemma Hits.mono {p x a b : ℝ} (h : Hits p x a) (ab : a ≤ b) : Hits p x b := by
  obtain ⟨z,h⟩ := h
  exact ⟨z,h.trans ab⟩

lemma Hits.nmul {p x a : ℝ} (h : Hits p x a) (n : ℕ) : Hits p (n*x) (n*a) := by
  induction n with
  | zero => exact Hits.small (by simp)
  | succ n ih => simpa [add_mul] using ih.add h

lemma reset {p : ℝ} (hp : 0 < p) (x : ℝ) :
    ∃ z : ℤ, x - z*p ∈ Set.Icc 0 p := by
  obtain ⟨z,h⟩ := (existsUnique_sub_zsmul_mem_Ico hp x 0).exists
  exact ⟨z,Set.Ico_subset_Icc_self (by simpa using h)⟩

variable {I : Type}

lemma recur [Finite I] (p : I → ℝ) (hp : ∀ i, 0 < p i)
    {ε : ℝ} (h : 0 < ε) (M : ℝ) :
    ∃ t, M ≤ t ∧ ∀ i, Hits (p i) t ε := by
  choose z hz using fun (n : ℕ) i => reset (hp i) n
  let u (n : ℕ) i := (n:ℝ) - z n i * p i
  have hu (n) : u n ∈ Set.Icc 0 p := ⟨fun i => (hz n i).1, fun i => (hz n i).2⟩
  obtain ⟨x,_,φ,g,lim⟩ := isCompact_Icc.tendsto_subseq hu
  have ev : ∀ᶠ n in atTop, ∀ i, dist (u (φ n) i) (x i) < ε/2 :=
    eventually_all.mpr fun i => (tendsto_pi_nhds.mp lim i).eventually
      (Metric.ball_mem_nhds _ (half_pos h))
  obtain ⟨n,hn⟩ := ev.exists
  obtain ⟨m,hm,le⟩ := (ev.and
    ((tendsto_natCast_atTop_atTop.comp g.tendsto_atTop).eventually
      (eventually_ge_atTop (M + φ n)))).exists
  refine ⟨(φ m:ℝ) - φ n, le_sub_iff_add_le.mpr le, ?_⟩
  intro i
  refine ⟨z (φ m) i - z (φ n) i,?_⟩
  rw [Int.cast_sub, sub_mul, sub_sub_sub_comm, ← Real.dist_eq]
  exact (dist_triangle_right _ _ (x i)).trans
    ((add_le_add (hm i).le (hn i).le).trans (by linarith))

variable {A : Type}

structure Source (A : Type) where
  period : A → ℝ
  pos : ∀ a, 0 < period a
  late (δ : ℝ) (h : 0 < δ) : ∀ᶠ t in atTop, ∃ a, |period a - t| ≤ δ

lemma Source.next (S : Source A) [Finite I] (a : I → A) (δ : ℝ)
    {ε : ℝ} (h : 0 < ε) :
    ∃ b, ∀ i, Hits (S.period (a i)) (S.period b - δ) ε := by
  obtain ⟨M,e⟩ := eventually_atTop.mp (S.late _ (half_pos h))
  obtain ⟨t,ht,g⟩ := recur (S.period ∘ a) (fun _ => S.pos _) (half_pos h) (M-δ)
  obtain ⟨b,hb⟩ := e (t+δ) (by linarith)
  refine ⟨b,fun i => ?_⟩
  simpa [Function.comp_def, show t+(S.period b-(t+δ)) = S.period b - δ by ring] using
    (g i).add (Hits.small hb)

namespace Source

variable [Finite I] (S : Source A)

lemma dense_fin (s : Finset I) {ε : ℝ} (h : 0 < ε) :
    ∃ (a : I → A) (R : ℝ), 0 ≤ R ∧
      ∀ x : I → ℝ, ∃ t ∈ Set.Icc 0 R, ∀ i ∈ s, Hits (S.period (a i)) (t - x i) ε := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    obtain ⟨_,a,_⟩ := (S.late _ h).exists
    exact ⟨fun _ => a,0,le_rfl,fun _ => ⟨0,⟨le_rfl,le_rfl⟩,by simp⟩⟩
  | @insert i s hi ih =>
    let δ := ε/3
    have pos : 0 < δ := by unfold δ; positivity
    obtain ⟨a,R,R0,g⟩ := ih pos
    obtain ⟨L,hL⟩ := exists_nat_gt (R/δ)
    have L0 := lt_of_le_of_lt (div_nonneg R0 pos.le) hL
    obtain ⟨b,step⟩ := S.next a δ (div_pos pos L0)
    have bp := S.pos b
    refine ⟨Function.update a i b, S.period b + L*S.period b, by positivity,?_⟩
    intro x
    obtain ⟨z,hz0,hz⟩ := reset bp (x i)
    let u := x i - z*S.period b
    obtain ⟨t,⟨t0,tt⟩,hit⟩ := g (fun j => x j-u)
    let n := ⌊t/δ⌋₊
    have ne : (n:ℝ) ≤ t/δ := Nat.floor_le (by positivity)
    have le := ne.trans ((div_le_div_of_nonneg_right tt pos.le).trans hL.le)
    have err : |(n:ℝ)*δ - t| ≤ δ := by
      rw [abs_le]
      have ne' : t/δ < n+1 := Nat.lt_floor_add_one _
      constructor
      · linarith [(div_lt_iff₀ pos).mp ne']
      · linarith [(le_div_iff₀ pos).mp ne]
    refine ⟨u + n*S.period b, ⟨add_nonneg hz0 (by positivity),
      add_le_add hz (mul_le_mul_of_nonneg_right le bp.le)⟩,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|jmem
    · rw [Function.update_self]
      refine ⟨(n:ℤ)-z, ?_⟩
      push_cast
      unfold u
      ring_nf
      simpa using h.le
    · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ jmem))]
      have nearness := ((step j).nmul n).mono
        (show (n:ℝ)*(δ/L) ≤ δ by
          calc _ ≤ L*(δ/L) := by gcongr
               _ = δ := by field_simp)
      rw [show u + n*S.period b - x j =
        (t - (x j-u)) + n*(S.period b-δ) + (n*δ-t) by ring]
      exact (((hit j jmem).add nearness).add (Hits.small err)).mono (by unfold δ; linarith)

lemma monochrome {ε : ℝ} (h : 0 < ε) (color : ℝ → I → Prop)
    (hc : ∀ᶠ t in atTop, ∃ i, color t i) :
    ∃ (i : I) (a : A), ∀ M x : ℝ, ∃ t ≥ M, color t i ∧ Hits (S.period a) (t-x) ε := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨a,R,-,g⟩ := S.dense_fin (I := I) Finset.univ h
  by_contra! bad
  choose M x miss using fun i => bad i (a i)
  obtain ⟨d,late⟩ := eventually_atTop.mp
    (hc.and (eventually_all.mpr fun i => eventually_ge_atTop (M i)))
  obtain ⟨t,⟨t0,-⟩,hit⟩ := g (fun i => x i - d)
  obtain ⟨⟨i,hi⟩,hm⟩ := late (t+d) (by linarith)
  apply miss i (t+d) (hm i) hi
  rw [show t+d-x i = t-(x i - d) by ring]
  exact hit i (Finset.mem_univ i)

theorem cover (δ : ℝ) (h : 0 < δ) (color : ℝ → I → Prop)
    (hc : ∀ᶠ t in atTop, ∃ i, color t i) :
    ∃ (i : I) (a : A) (J : Type), Finite J ∧
      ∀ M : ℝ, ∃ f : J → ℝ,
        (∀ j, M ≤ f j ∧ color (f j) i) ∧
        ∀ x : ℝ, ∃ (j : J) (k : ℤ), x + k*S.period a ∈ Set.Ioo (f j) (f j+δ) := by
  have h4 : 0 < δ/4 := by positivity
  obtain ⟨i,a,g⟩ := S.monochrome h4 color hc
  obtain ⟨J,_,fin,net⟩ :=
    (isCompact_Icc (a := 0) (b := S.period a)).finite_cover_balls h4
  refine ⟨i,a,J,fin,?_⟩
  intro M
  choose f ge col hit using fun j : J => g M (j.val-δ/2)
  refine ⟨f,fun j => ⟨ge j,col j⟩, ?_⟩
  intro x
  obtain ⟨z,hz⟩ := reset (S.pos a) x
  obtain ⟨y,m,d⟩ := Set.mem_iUnion₂.mp (net hz)
  let j : J := ⟨y,m⟩
  have d' : |x-z*S.period a-j.val| < δ/4 := d
  obtain ⟨w,hw⟩ := hit j
  refine ⟨j,w-z,?_⟩
  rw [abs_le] at hw
  rw [abs_lt] at d'
  push_cast
  constructor <;> linarith

end Source

open PNT

def prime (D : ℝ) (hD : 0 < D) (pnt : Basic) (good : Nat.Primes → Prop)
    (hg : ∀ᶠ p in cofinite, good p) : Source {p : Nat.Primes // good p} where
  period p := D * logp p
  pos _ := mul_pos hD (logp_pos _)
  late δ h := by
    rw [eventually_cofinite] at hg
    obtain ⟨M,hm⟩ := (Set.Finite.image logp hg).bddAbove
    have lim : Tendsto (· / D) atTop atTop := tendsto_id.atTop_div_const hD
    filter_upwards [lim.eventually (pnt.prime (div_pos h hD)),
      lim.eventually (eventually_ge_atTop M)] with t ht tm
    obtain ⟨p,l,r⟩ := ht
    rw [add_zero] at l
    rw [← add_div] at r
    have gp : good p := by
      by_contra np
      exact (tm.trans_lt l).not_ge (hm ⟨p,np,rfl⟩)
    refine ⟨⟨p,gp⟩,?_⟩
    change |D*logp p-t| ≤ δ
    rw [abs_le]
    constructor
    · linarith [(div_lt_iff₀ hD).mp l]
    · linarith [(lt_div_iff₀ hD).mp r]

end Sweep

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
