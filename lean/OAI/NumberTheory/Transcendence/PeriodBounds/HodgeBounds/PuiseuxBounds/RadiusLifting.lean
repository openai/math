module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.DiskConvergence
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Torsor
public import Mathlib.GroupTheory.PGroup
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFibers
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Rigidity
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.BranchEstimates
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Nonarchimedean radius lifting for finite torsors over root disks

API at end. Uses rigidity over annuli (common with H.13).

Scheme:
* Compute on a band in the low root variable. The generic fiber
  splits at low level by hypothesis.
* Hence high-level monodromy goes into the kernel, a p-group.
  After the standard shrink, monodromy factors through the power
  covering of degree the kernel order.
* We can always enlarge high-level root indices to be divisible
  by this. Thus on appropriate bands in the high-level variable,
  we get a solution over the analytic ring.
* Restrict to inner sub-band to compare with the given formal series
  (assumed convergent near zero). Thus it converges.
* The power covering enters simply through a pullback on functions
  and an identity. First verify this pullback acts on Band functions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

open MarkedSystems LaurentSeries Function Filter Topology

variable {K R : Type} [NontriviallyNormedField K] [CommRing R]

namespace Band

def power (U : Band K) (n : ℕ+) : Band K where
  scale b := U.scale b ^ n.val
  ne b := pow_ne_zero _ (U.ne b)
  width := by
    simpa using pow_lt_pow_left₀ U.width (norm_nonneg _) n.pos.ne'

@[simp] lemma power_hi (U : Band K) (n) :
    (U.power n).hi = U.hi ^ n.val :=
  norm_pow _ _

variable [IsUltrametricDist K] [CompleteSpace K]
  (U : Band K) (n : ℕ+)

/-- Coefficients of f, reindexed for the power substitution. -/
def stretched (f : (U.power n).A) (i : ℤ) : K :=
  if (n.val : ℤ) ∣ i then (U.power n).coeff f (i / n.val) else 0

@[simp] lemma stretched_hit (f) (i) :
    U.stretched n f (n.val * i) = (U.power n).coeff f i := by
  rw [stretched, ite_eq_left (dvd_mul_right ..), Int.mul_ediv_cancel_left _ (by positivity)]

lemma stretched_dvd {f} {i} (h : U.stretched n f i ≠ 0) : (n.val : ℤ) ∣ i :=
  by_contra fun hn => h (ite_eq_right hn)

lemma stretched_decays (f) : U.Decays (U.stretched n f) := by
  intro b
  rw [← NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    ← (mul_right_injective₀ (by positivity : (n.val : ℤ) ≠ 0)).summable_iff]
  · simp only [Function.comp_def, stretched_hit, zpow_mul, zpow_natCast]
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
    exact (U.power n).decays f b
  intro i hi
  rw [stretched, ite_eq_right, zero_mul]
  rintro ⟨j, rfl⟩
  exact hi ⟨j, rfl⟩

lemma stretched_mul (f g) (i : ℤ) :
    HasSum (fun k : ℤ × ℤ => if k.1 + k.2 = i then
      U.stretched n f k.1 * U.stretched n g k.2 else 0) (U.stretched n (f * g) i) := by
  have inj := mul_right_injective₀ (by positivity : (n.val : ℤ) ≠ 0)
  rw [← (inj.prodMap inj).hasSum_iff]
  · simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, stretched_hit, ← mul_add]
    by_cases h : (n.val : ℤ) ∣ i
    · obtain ⟨j, rfl⟩ := h
      simp only [inj.eq_iff, stretched_hit]
      exact (U.power n).coeff_mul ..
    · simp [stretched, h, show ∀ j : ℤ, ↑n.val * j ≠ i from fun j e => h ⟨_, e.symm⟩]
  · rintro ⟨x,y⟩ h
    dsimp
    split
    · by_contra ne
      obtain ⟨a,b⟩ := mul_ne_zero_iff.mp ne
      obtain ⟨x, rfl⟩ := U.stretched_dvd n a
      obtain ⟨y, rfl⟩ := U.stretched_dvd n b
      exact h ⟨(x,y), rfl⟩
    · rfl

lemma stretched_mon (j i : ℤ) :
    U.stretched n ((U.power n).mon j) i = if ↑n.val * j = i then 1 else 0 := by
  by_cases h : (n.val : ℤ) ∣ i
  · obtain ⟨k, rfl⟩ := h
    have inj := mul_right_injective₀ (by positivity : (n.val : ℤ) ≠ 0)
    simp only [stretched_hit, coeff_mon, inj.eq_iff]
  · rw [stretched, ite_eq_right h, ite_eq_right (fun e => h ⟨_, e.symm⟩)]

lemma pull :
    ∃ P : (U.power n).A →+* U.A, Injective P ∧
      P (U.power n).X = U.mon n.val ∧
      ∀ f, U.coeff (P f) = U.stretched n f := by
  choose P h using fun f => U.surj_coeff (U.stretched_decays n f)
  have mon (i) : P ((U.power n).mon i) = U.mon (n.val * i) :=
    U.ext fun _ => by rw [h, stretched_mon, coeff_mon]
  have inj : Injective P := fun f g e => (U.power n).ext fun i => by
    rw [← U.stretched_hit n, ← h, e, h, stretched_hit]
  refine ⟨{
    toFun := P
    map_one' := by simpa using mon 0
    map_zero' := U.ext fun _ => by simp [h, stretched]
    map_add' := fun _ _ => U.ext fun _ => by
      rw [h, coeff_add, h, h, stretched, stretched, stretched]; split <;> simp
    map_mul' := fun f g => U.ext fun i => by
      rw [h]
      refine (U.stretched_mul n f g i).unique ?_
      rw [← h, ← h]; exact U.coeff_mul ..
  }, inj, show P ((U.power n).mon 1) = _ from (by rw [mon, mul_one]), h⟩

end Band

lemma laur_mul (f g : K⸨X⸩) (i : ℤ) :
    HasSum (fun k : ℤ × ℤ => if k.1 + k.2 = i then f.coeff k.1 * g.coeff k.2 else 0)
      ((f * g).coeff i) := by
  rw [HahnSeries.coeff_mul]
  let s := Finset.antidiagonal f.isPWO_support g.isPWO_support i
  let F (k : ℤ × ℤ) := if k.1 + k.2 = i then f.coeff k.1 * g.coeff k.2 else 0
  have hh : ∑ k ∈ s, f.coeff k.1 * g.coeff k.2 = ∑ k ∈ s, F k :=
    Finset.sum_congr rfl fun _ hk => (ite_eq_left (Finset.mem_antidiagonal.mp hk).2.2).symm
  rw [hh]
  apply hasSum_sum_of_ne_finset_zero
  · intro k hk
    split
    · rename_i h
      by_contra ne
      obtain ⟨a,b⟩ := mul_ne_zero_iff.mp ne
      exact hk (Finset.mem_antidiagonal.mpr ⟨a,b,h⟩)
    · rfl

open Band

variable [IsUltrametricDist K] [CompleteSpace K]

lemma FloatsAll.band {α : R →+* K⸨X⸩} {d} (h : FloatsAll α d) {U : Band K}
    (hu : U.hi < Real.exp (-d)) :
    ∃ P : R →+* U.A, ∀ a, U.coeff (P a) = (α a).coeff := by
  have dec (a) : U.Decays (α a).coeff := fun b =>
    (h a ⟨U.ne b, (U.le_hi b).trans_lt hu⟩).hasSum.summable.tendsto_cofinite_zero
  choose P hp using fun a => U.surj_coeff (dec a)
  exact ⟨{
    toFun := P
    map_zero' := U.ext fun _ => by simp [hp]
    map_one' := U.ext fun _ => by simp [hp, HahnSeries.coeff_one, eq_comm]
    map_add' := fun _ _ => U.ext fun _ => by simp [hp]
    map_mul' := fun _ _ => U.ext fun _ => by
      rw [hp, map_mul]
      refine (laur_mul ..).unique ?_
      rw [← hp, ← hp]
      exact U.coeff_mul ..
  }, hp⟩

variable {G H : Type} [Group G] [Group H] {r : G →* H}

def weft [Algebra ℚ R] [Countable R] (T : Torsor R G) : Weft R G where
  A := T
  act := T.act
  nonempty := T.nonempty_sol
  regular := by
    intro _ _ _ j s
    have b := (bijective_iff_existsUnique _).mpr (T.unique_pushSol j s)
    simpa [Function.comp_def, Torsor.pushSol] using b.comp inv_bijective

lemma kernel_rep {S Ω : Type} [CommRing S] [Field Ω] [IsAlgClosed Ω]
    {T : Weft R G} {B : Weft R H} (w : Shuttle r T B)
    (f : R →+* S) (j : S →+* Ω)
    (s : Sol f B) (t : Sol (j.comp f) T) :
    ∃ ρ : fixes j →* r.ker, Tracked ρ ∧
      ∀ σ, ρ σ = 1 → ∀ a, σ.val (t a) = t a := by
  let inc := Subgroup.inclusion (fixes_le (i := j) f rfl)
  have bot (u : Sol (j.comp f) B) (σ : fixes j) : B.rep u (inc σ) = 1 := by
    obtain ⟨g, rfl⟩ := (B.bijective_turn (s.map j)).surjective u
    let u := B.turn (s.map j) g
    apply (B.bijective_turn u).injective
    rw [Weft.turn_one]
    exact Sol.ext fun a => (B.act_rep u _ a).trans (σ.property _)
  let ρ := ((T.rep t).comp inc).codRestrict r.ker fun σ =>
    (w.rep t (inc σ)).symm.trans (bot _ _)
  refine ⟨ρ, ((T.tracked t).restrict f rfl).mono (fun _ _ e => Subtype.ext e), ?_⟩
  intro σ h a
  have e : T.rep t (inc σ) = 1 := congrArg Subtype.val h
  change (inc σ).val _ = _
  simpa [e] using (T.act_rep t (inc σ) a).symm

variable [CharZero K] [IsAlgClosed K]
variable [Algebra ℚ R] [Countable R] [Finite G] {p : ℕ} [Fact (Nat.Prime p)]
  {F : Torsor R G} {L : Torsor R H}

lemma descend (hg : IsPGroup p r.ker) (π : TorsorMap r F L)
    {U V : Band K} (h : Inside U V (‖(Nat.card r.ker : K)‖ ^ 2))
    {W : Band K} {P : U.A →+* W.A} (hp : Injective P)
    (root : ∃ x, x ^ Nat.card r.ker = P U.X)
    (f : R →+* V.A) (s : Sol f L) :
    Nonempty (Sol ((P.comp (clip h.le).toRingHom).comp f) F) := by
  obtain ⟨Ω, _, _, j, hj⟩ := Shuttle.generic W.A
  let j' := j.comp P
  let i := j'.comp (clip h.le).toRingHom
  have sees : Sees j' i := ⟨h.le, rfl⟩
  obtain ⟨t⟩ := F.nonempty_sol (i.comp f)
  obtain ⟨ρ, ht, hit⟩ := kernel_rep
    (⟨π.ψ, π.comm⟩ : Shuttle r (weft F) (weft L)) f i s t
  obtain ⟨x, hx⟩ := root
  have ex : j x ^ Nat.card r.ker = j' U.X := by rw [← map_pow, hx]; rfl
  have fixed (σ : fixes j) (a : F) : σ.val (t a) = t a := by
    let σ' := Subgroup.inclusion (fixes_le (i := j) P rfl) σ
    have h1 := on_root h hg (show Injective j' from hj.comp hp)
      sees ρ ht ex σ' (σ.property _)
    exact hit _ h1 a
  obtain ⟨z, _⟩ := fixed_sol hj ((P.comp (clip h.le).toRingHom).comp f)
    (i := i.comp f) rfl t fixed
  exact ⟨z⟩

variable {A : L →+* K⸨X⸩} {B : F →+* K⸨X⸩} {d small : ℝ}

lemma band_step (hg : IsPGroup p r.ker) (π : TorsorMap r F L) {n : ℕ+}
    (hn : Nat.card r.ker ∣ n.val)
    (base : ∀ a, B (algebraMap R F a) = expand n (A (algebraMap R L a)))
    (ha : FloatsAll A d) (hb : FloatsAll B small)
    {U V W : Band K} (h : Inside (U.power n) V (‖(Nat.card r.ker : K)‖ ^ 2))
    (hv : V.hi < Real.exp (-d)) (hw : W ≤ U) (lt : W.hi < Real.exp (-small)) (b : F) :
    ∃ z : U.A, U.coeff z = (B b).coeff := by
  obtain ⟨P, hp, ex, coeff⟩ := U.pull n
  obtain ⟨s, hs⟩ := ha.band hv
  obtain ⟨t, ht⟩ := hb.band lt
  obtain ⟨k, ek⟩ := hn
  have root : U.mon k ^ Nat.card r.ker = P (U.power n).X := by
    rw [mon_pow, ex, ek, Nat.cast_mul, mul_comm]
  obtain ⟨u⟩ := descend hg π h hp ⟨_, root⟩
    (s.comp (algebraMap R L)) ⟨s, fun _ => rfl⟩
  let u' := (clip hw).toRingHom.comp u.toRingHom
  have same : u'.comp (algebraMap R F) = t.comp (algebraMap R F) :=
    RingHom.ext fun a => W.ext fun i => by
      change W.coeff (clip hw (u _)) i = W.coeff (t _) i
      rw [coeff_clip, ht, base, u.commutes]
      change U.coeff (P (clip h.le (s _))) i = _
      rw [coeff, stretched, coeff_expand, coeff_clip, hs]
  obtain ⟨g, hg, _⟩ := F.unique_push u' t same
  have eq : clip hw (u (F.act g⁻¹ b)) = t b := DFunLike.congr_fun hg b
  exact ⟨u (F.act g⁻¹ b), funext fun _ => by rw [← coeff_clip hw, eq, ht]⟩

lemma lift_large (hg : IsPGroup p r.ker) (π : TorsorMap r F L) {n : ℕ+}
    (hn : Nat.card r.ker ∣ n.val)
    (base : ∀ a, B (algebraMap R F a) = expand n (A (algebraMap R L a)))
    (ha : FloatsAll A d) (hb : FloatsAll B small) :
    FloatsAll B ((d - 2 * Real.log ‖(Nat.card r.ker : K)‖) / n.val) := by
  let q := ‖(Nat.card r.ker : K)‖
  have qp : 0 < q := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have q1 : q ≤ 1 := IsUltrametricDist.norm_natCast_le_one ..
  intro b x hx
  obtain ⟨W, hW⟩ := tiny K (lt_min (Real.exp_pos (-small)) (norm_pos_iff.mpr hx.1))
  obtain ⟨lt, wx⟩ := lt_min_iff.mp hW
  obtain ⟨U, ulo, xu, u⟩ := cofinal K (W.pos _) (W.lt.trans wx).le hx.2
  have pu : (U.power n).hi < Real.exp (-d) * q ^ 2 := by
    rw [power_hi]
    refine (pow_lt_pow_left₀ u (U.pos _).le n.pos.ne').trans_eq ?_
    rw [← Real.exp_nat_mul, ← neg_mul_eq_mul_neg,
      mul_div_cancel₀ _ (by positivity), neg_sub, Real.exp_sub]
    rw [two_mul, Real.exp_add, Real.exp_log qp, div_eq_mul_inv, mul_comm, Real.exp_neg, sq]
  obtain ⟨V, h, hv⟩ := enlarge (pow_pos qp _) (pow_le_one₀ qp.le q1) pu
  have hw : W ≤ U := ⟨ulo.le, (wx.trans xu).le⟩
  obtain ⟨z, hz⟩ := band_step hg π hn base ha hb h hv hw lt b
  refine reads_of_bound (C := ‖U.rim true z‖) (fun i => ?_) hx.1 xu
  simpa [rim_coeff, hz, hi, rad] using (U.rim true z).norm_coeff_le i

/-- Radius lifting. If a low-level strand converges on the punctured disk,
a higher strand in a root variable, known merely to converge on *some*
punctured disk, converges with radius loss allowed by the shrink factor of
marking rigidity, in the *original* variable (so divide depth by root index).

Needn't be a lift of the specific low-level strand — only compare on
the base. -/
public theorem floatsAll_lift (hg : IsPGroup p r.ker) (π : TorsorMap r F L) {n : ℕ+}
    (base : ∀ a, B (algebraMap R F a) = expand n (A (algebraMap R L a)))
    (ha : FloatsAll A d) (hb : FloatsAll B small) :
    FloatsAll B ((d - 2 * Real.log ‖(Nat.card r.ker : K)‖) / n.val) := by
  let m : ℕ+ := ⟨Nat.card r.ker, Nat.card_pos⟩
  have dvd : Nat.card r.ker ∣ (m * n).val := dvd_mul_right _ _
  intro b
  apply (floats_expand m).mp
  rw [div_div, mul_comm _ (m.val : ℝ), ← Nat.cast_mul, ← PNat.mul_coe]
  refine lift_large hg π dvd ?_ ha (hb.expand m) b
  intro a
  change expand m (B _) = _
  rw [base, expand_mul]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
