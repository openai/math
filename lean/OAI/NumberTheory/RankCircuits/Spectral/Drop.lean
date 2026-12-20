module

public import OAI.NumberTheory.RankCircuits.Spectral.Inoculate
public import OAI.NumberTheory.RankCircuits.EC.Clear
public import OAI.NumberTheory.RankCircuits.EC.Localize

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

variable {E : Env} (J : Job E)

/-- Archimedean safety margin. -/
def bar := ⌈Real.exp ((J.k : ℝ)^64)⌉₊ + 2

def float : J.K := J.bar + J.inoculant

def drop (x : Grid J.d) : J.K := J.read (E.T.zeta (x + J.b)) + J.float

lemma drop_input_grid (x : Grid J.d) : x + J.b ∈ grid (J.d^8) :=
  (grid _).add_mem
    (grid_mono (dvd_pow_self _ (by decide : 8 ≠ 0)) x.property) J.b_grid

lemma small_grid_full : grid (J.d^8) ≤ grid J.fullN :=
  grid_mono (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _)

private lemma mem (x : Grid J.d) : E.T.zeta (x + J.b) ∈ J.S :=
  J.zeta_mem (E.grid_level _ (J.small_grid_full (J.drop_input_grid x)))
    (torsion_of_grid (J.drop_input_grid x))

lemma incl_drop (x : Grid J.d) :
    J.incl (J.drop x) = E.T.zeta (x + J.b) + J.incl J.float := by
  rw [drop, map_add, J.incl_read (mem ..)]

lemma drop_localizes {n : ℕ} [NeZero n] (h : n ∣ J.d) :
    E.T.Localizes 2 (fun x : Grid n =>
      J.incl (J.drop ⟨_, grid_mono h x.property⟩)) := by
  simp only [incl_drop]
  exact (E.T.localizes_zeta (fun e => J.b_not_main
    (E.grid_level _ (grid_mono (h.trans J.d_dvd) (mem_grid.mpr e))))).add_const _

private def pre (x : Grid J.d) := J.read (E.T.zeta (x + J.b)) + J.bar

private lemma orbit (x : Grid J.d) (σ : J.Gal) :
    ∃ r : ℕ, 0 < r ∧ r ≤ J.d^256 ∧ (σ^r) (pre J x) = pre J x := by
  let f (i : Fin (J.d^256+1)) : Grid (J.d^8) :=
    ⟨_, (E.auto_grid (J.act (σ^i.val))).mpr (J.drop_input_grid x)⟩
  have lt : Fintype.card (Grid (J.d^8)) < Fintype.card (Fin (J.d^256+1)) := by
    rw [Grid.card, Fintype.card_fin, ← pow_mul]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_right J.d_pos (by decide))
  have loss : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f lt
    exact (lt_or_gt_of_ne ne).elim (fun h => ⟨_,_,h,e⟩) (fun h => ⟨_,_,h,e.symm⟩)
  have read (i : Fin (J.d^256+1)) : J.incl ((σ^i.val) (pre J x)) = E.T.zeta (f i) + J.bar := by
    rw [pre,map_add,map_natCast,map_add,map_natCast,J.act_read _ (mem ..),
      ← E.auto_zeta _ (torsion_of_grid (J.drop_input_grid x))]
  obtain ⟨i,j,ij,e⟩ := loss
  refine ⟨j.val-i.val, by omega, by omega, ?_⟩
  apply (σ^i.val).injective
  apply J.incl.injective
  rw [← AlgEquiv.mul_apply, ← pow_add, show i.val + (j.val-i.val) = j.val by omega,
    read, read, e]

lemma drop_ne [PlaceAPI] (x : Grid J.d) : J.drop x ≠ 0 := by
  rw [drop, float, ← add_assoc]
  exact J.inoculated_ne _ (orbit J x)

lemma drop_lower [PlaceAPI] (x : Grid J.d)
    {p : Nat.Primes} (hp : J.Test p) (v : FinEmb J.K p) :
    1 ≤ ‖v (J.drop x)‖ := by
  rw [drop, float, ← add_assoc]
  exact J.lower_inoculated hp.2 (E.clean_coprime hp.1) v _ (orbit J x)

lemma inoculant_unit (w : World) : w.v (J.incl J.inoculant) = 1 :=
  w.v_of_pow (NeZero.pos J.inocDepth) (by rw [← map_pow,J.inoculant_pow,map_one])

lemma clear_float : E.Clear (4 + (J.k : ℝ)^64) (J.incl J.float) := by
  let t := (J.k : ℝ)^64
  have pos : 0 ≤ t := by unfold t; positivity
  rw [float,map_add,map_natCast,show 4+t = 1+(3+t) by ring]
  apply Base.Clear.add
  · intro w
    cases w with
    | fin => exact (Mist.Ultra.nat ..).trans (E.one_le_allow _ (by positivity))
    | inf =>
      rw [World.inf_nat, Base.allow_inf, bar, Real.exp_add]
      push_cast
      change (⌈Real.exp t⌉₊ : ℝ) + _ ≤ _
      nlinarith [Nat.ceil_lt_add_one (Real.exp_pos t).le, Real.one_le_exp pos,
        Real.add_one_le_exp 3]
  · intro w
    rw [inoculant_unit]
    exact E.one_le_allow _ (by positivity)

variable (x : Grid J.d) (hz : E.Clear ((J.k : ℝ)^64) (E.T.zeta (x + J.b)))
include hz

lemma clear_drop : E.Clear ((J.k : ℝ)^100) (J.incl (J.drop x)) := by
  rw [incl_drop]
  refine ((hz.mono ?_).add J.clear_float).mono ?_
  · exact le_add_of_nonneg_left (by norm_num)
  · have h : (100 : ℝ) ≤ J.k := by exact_mod_cast J.k_large
    have o : (1 : ℝ) ≤ J.k := by linarith
    apply le_trans _ (pow_le_pow_right₀ o (by decide : 64+1 ≤ 100))
    rw [pow_succ _ 64]
    nlinarith [one_le_pow₀ (n := 64) o]

lemma drop_unit [PlaceAPI] {p : Nat.Primes} (hp : J.Test p) (v : FinEmb J.K p) :
    ‖v (J.drop x)‖ = 1 := by
  have h := J.clear_drop x hz (.fin (J.fin v))
  rw [World.v_fin, fin_incl, Base.allow_fin, ite_eq_right hp.1] at h
  exact h.antisymm (J.drop_lower x hp v)

lemma drop_arch (v : Arch J.K) : 1 ≤ ‖v (J.drop x)‖ := by
  let w := World.inf (J.arch v)
  have e : (J.bar : ℂ) =
      J.incl (J.drop x) - E.T.zeta (x + J.b) - J.incl J.inoculant := by
    rw [incl_drop,float,map_add,map_natCast]; abel
  have key : (J.bar : ℝ) ≤ ‖v (J.drop x)‖ + w.v (E.T.zeta (x + J.b)) + 1 := by
    rw [← World.inf_nat (J.arch v), e, ← J.inoculant_unit w, ← J.arch_incl v,
      ← World.v_inf]
    have sub (a b) : w.v (a-b) ≤ w.v a + w.v b := by simpa using w.v.sub_le a 0 b
    exact (sub ..).trans (by gcongr; exact sub ..)
  have h := hz w
  rw [Base.allow_inf] at h
  rw [bar] at key
  push_cast at key
  linarith [Nat.le_ceil (Real.exp ((J.k : ℝ)^64))]

end OAI.NumberTheory.RankCircuits.EC.Job
