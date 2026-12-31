module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Returns
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Peel.PeelKS
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Peel.PeelPress
public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DayCash.Bill
import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CostGap

/-!
# Peeling

For a pitched duplex in a normalized lamp, the high plate at yaw z is
certified by StrongPeels when the target yaw can stop a little early.

At a peeling:
* width x of source is also used as width increment.
* d+1 outer axes (of length d+1 chunks) via pitch at yaw zero.
  Outer axis needs no strike, hence whole length fits. This gives
  joint detection of the target by two KS laws on the same cube,
  at yaws zero and target respectively.
* For generation each full block pays z/(d+1) per chunk (strike
  available). KS to the last layer generates the source plate
  from yaw d*z/(d+1) in the advanced width; also pays for the target
  from yaw target-z/(d+1) there. The yaw difference doesn't change.
* Thus if target yaw starts short by z*(d/(d+1))^n, one gets an
  n-step certificate.
* Conclude by continuity of target prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Peel

open scoped Ac
open Filter
open Supply
open scoped Topology
open PIT
open Cube

private lemma mapped {N C : Ac} (F : AF N C) {n : ℕ} {X : Vtx n → N}
    (e : ∀ s t, Edge s t → Mor (X s) (X t))
    {k} (h : diff _ e k ≫ₐ diff _ e (k+1) = 0) :
    let g := fun s t a => F.map (e s t a)
    diff _ g k ≫ₐ diff _ g (k+1) = 0 := by
  classical
  intro g
  have ent m t s : bipro.entry (diff _ g m) t s =
      F.map (bipro.entry (diff _ e m) t s) := by
    simp only [entry_diff]
    by_cases a : Edge s.val t.val
    · rw [inc_edge a, inc_edge a]
      have sg : sign s.val t.val ^ 2 = 1 := by rw [pow_two, a.sign_sq]
      rcases sq_eq_one_iff.mp sg with b | b <;> simp [b, g]
    · rw [inc_zero a, inc_zero a, AF.map_zero]
  apply bipro.ext
  intro t s
  simp only [bipro.entry_seq, ent, ← AF.map_seq, ← AF.map_sum, bipro.entry_zero]
  rw [← bipro.entry_seq, h, bipro.entry_zero, AF.map_zero]

lemma squares [Fire.GapKit] {I : Type} {s : Station I} {M : Machine I} {p : Lamps M}
    {b d : ℕ} {punch : Brand M}
    {Y : Fin (d+1) → I → Tokens} {E : Battery M} {f : ∀ j, StepOp (Y j) E} {w}
    (h : Pitched s b punch d 1 w 0 f) : SpokesSquared p s f := by
  intro x A m _ fit
  filter_upwards [fit.disj, h.disj, runs h] with i ad d v
  obtain ⟨_, hv⟩ := v
  let D v := A i ∪ fill Y v i
  have z := Fire.GapKit.bolt_zero (A := D) (Y := fun j => Y j i)
    (grade_valid (M.R i) (A i ∪ full Y i))
    (fun _ => Finset.union_subset_union (Finset.Subset.refl _) (DayCash.fill_sub _))
    (fun _ _ _ e => DayCash.fill_step ad d e)
    hv 0
  exact mapped (p i).eval _ z

variable {I : Type} {s : Station I} {M : Machine I} {p : Lamps M}
  {b d : ℕ} {D : Duplex p ℚ} {a : ℚ} {punch : Brand M}

structure Fuel (s : Station I) (b : ℕ) (punch : Brand M) (d : ℕ) (a : ℚ)
    (D : Duplex p ℚ) : Prop extends Pledge s b punch d a D where
  bal (i) : (p i).Balanced
  trim : s.trim = RoleSpare s.U
  starts : s.starts = (fun i => (s.K i).Struck s.F b)
  pos : 0 < a

namespace Fuel
variable (h : Fuel s b punch d a D)
include h

lemma low (z) : D.lo z = ⊥ := by
  rw [h.flat.low]
  funext i A
  change ((p i).τ.app _).push _ = ⊥
  rw [(h.bal i).dark, Mor.zero_push]

section
variable {Y : Fin (d+1) → I → Tokens} {E : Battery M} {f : ∀ j, StepOp (Y j) E}
  {x w : Qty} {z c : ℚ}

omit h in
lemma rank (f' : Pitched s b punch d 1 w c f) : RankOne M s.U E :=
  (runs f').mono fun _ e =>
    let ⟨_, he⟩ := e
    he.one

lemma walks (v : Live s.F a w c) (f' : Pitched s b punch d 1 w c f) :
    WalksFee s D (head s.F a) w c f := by
  simpa only [one_smul] using h.toPledge.pitch 1 w c zero_lt_one v f f'

lemma move (v : Live s.F a w c) (f' : Pitched s b punch d 1 w c f)
    (u : Live s.F a x z) (j) : OrdPay s x (D.hi z) (D.hi (z+c)) (f j) :=
  (h.walks v f').pay (h.flat.zone.symm ▸ u) j false

lemma ks (v : Live s.F a w c) (f' : Pitched s b punch d 1 w c f)
    (u : Live s.F a x z) :
    OrdKS s x (fun i => D.hi (z + level i • c)) (fun _ => ⊥) f := by
  have vl (n : ℕ) : Live s.F a (x + n • w) (z + n • c) := by
    induction n with
    | zero => simpa using u
    | succ n ih =>
      simpa only [succ_nsmul, ← add_assoc] using ih.add v
  simpa only [h.low] using (h.walks v f').cube x z (fun i => vl (level i))

/-- Outer block: jointly detect both the plate and the zero floor. -/
lemma raises [Fire.GapKit] {y : Qty} {z' : ℚ} (u : Live s.F a x z) (t : Live s.F a y z')
    (v : Live s.F a w 0) (k : Kit s b w 0 Y) :
    StrongJointRaise s x y (D.hi z) (D.hi z') (D.hi z) (D.hi z') Y := by
  obtain ⟨E, f, f'⟩ := pitch k h.mints
  have total := h.ks v f' (live_zero h.pos t.white)
  simp only [smul_zero, add_zero, h.flat.zero] at total
  refine ⟨E, f, rank f', ?_, joint h.bal (squares f') total ?_,
    joint h.bal (squares f') total (zeroKS h.bal)⟩
  · simpa only [add_zero] using h.move v f' u
  · simpa only [smul_zero, add_zero] using h.ks v f' t

end

lemma step [Fire.GapKit] {x y w : Qty} {z l c : ℚ}
    (u : Live s.F a x z) (t : Live s.F a y l)
    (v : Live s.F a w c) (e : (d+1) • c = z)
    (big : Live s.F a ((d+1) • w) 0) (drop : Live s.F a (y + d • w) (l-c))
    (prev : Stage s (x + d • w) (y + d • w) (D.hi (d • c)) (D.hi (l-c))) :
    Stage s x y (D.hi z) (D.hi l) := by
  refine .peelPack (R := D.hi z) (S := D.hi l) (d+1) d
    ⟨v.white.supports, v.white.nonneg⟩ ?_ prev
  intro Y bl disj
  have k j := kit h.trim h.starts (bl j) c
  refine ⟨h.raises u t big (kitFull k disj), fun j => ?_⟩
  obtain ⟨E, f, f'⟩ := pitch (k j) h.mints
  refine ⟨E, f, rank f', ?_, ?_⟩
  · have g := h.ks v f' (live_zero h.pos u.white)
    simpa only [zero_add, e] using
      (generate (P := fun i => D.hi (0 + i • c)) d rfl h.bal g)
  · simpa only [sub_add_cancel] using h.move v f' drop

def β (d : ℕ) : ℚ := d / ((d : ℚ)+1)
def inset (d : ℕ) (z : ℚ) (n : ℕ) : ℚ := z * (1 - β d ^ n)

omit h in
lemma βnonneg : 0 ≤ β d := by unfold β; positivity

omit h in
lemma βlt : β d < 1 := (div_lt_one (by positivity)).mpr (lt_add_one _)

omit h in
lemma inset_bounds {z : ℚ} (hz : 0 ≤ z) (n : ℕ) :
    0 ≤ inset d z n ∧ inset d z n ≤ z :=
  ⟨mul_nonneg hz (sub_nonneg.mpr (pow_le_one₀ βnonneg βlt.le)),
    mul_le_of_le_one_right hz (sub_le_self _ (pow_nonneg βnonneg _))⟩

omit h in
lemma inside {x : Qty} {z} (u : Live s.F a x z) (n : ℕ) :
    Live s.F a x (inset d z n) :=
  ⟨u.white, (inset_bounds u.nonneg n).1, (inset_bounds u.nonneg n).2.trans u.le⟩

lemma inset_stage [Fire.GapKit] {x y : Qty} {z}
    (u : Live s.F a x z) (t : Live s.F a y z) (n : ℕ) :
    Stage s x y (D.hi z) (D.hi (inset d z n)) := by
  induction n generalizing x y z with
  | zero =>
    rw [inset, pow_zero, sub_self, mul_zero, h.flat.zero]
    exact .top
  | succ n ih =>
    let c : ℚ := z / ((d : ℚ) + 1)
    have hc : 0 ≤ c := div_nonneg u.nonneg (by positivity)
    have e : (d + 1) • c = z := by
      rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      exact mul_div_cancel₀ _ (by positivity)
    have v : Live s.F a x c :=
      ⟨u.white, hc, (div_le_self u.nonneg (by simp)).trans u.le⟩
    have more {y} (t : Live s.F a y z) (k : ℕ) :
        Live s.F a (y + k • x) (k • c) := by
      induction k with
      | zero => simpa using live_zero h.pos t.white
      | succ k hk =>
        simpa only [succ_nsmul, ← add_assoc] using hk.add v
    have big : Live s.F a ((d+1) • x) 0 := by
      rw [succ_nsmul']
      exact live_zero h.pos (more u d).white
    have recede : inset d z (n+1) - c = inset d (d • c) n := by
      have f : z * β d = d • c := by rw [β, nsmul_eq_mul]; unfold c; ring
      rw [inset, inset, pow_succ, mul_sub, mul_one, mul_left_comm, f]
      rw [succ_nsmul] at e
      rw [← e]
      ring
    apply h.step u (inside t _) v e big
    · rw [recede]
      exact inside (more t d) _
    · rw [recede]
      exact ih (more u d) (more t d)

omit h in
lemma swap (bal : ∀ i, (p i).Balanced) (P Q : Plate p) (A m i) :
    plateQuote s P Q A m i =
      plateQuote s P ⊥ A m i - plateQuote s Q ⊥ A m i + plateQuote s Q P A m i := by
  simp only [plateQuote, (bal i).value, defect_inf, show (⊥ : Plate p).cut i (A i) = ⊥ from rfl,
    inf_bot_eq, inf_comm]
  ring

omit h in
lemma upTo_self (bal : ∀ i, (p i).Balanced) (P : Plate p) (x) {δ : ℝ} (e : 0 < δ) :
    OrdLEUpTo s x P P δ :=
  fun _ _ _ => .of_forall fun i => by
    simpa [(bal i).value, defect_inf] using e.le

lemma small {y : Qty} {z} (t : Live s.F a y z) {δ : ℝ} (e : 0 < δ) :
    ∃ n, OrdLEUpTo s y (D.hi (inset d z n)) (D.hi z) δ := by
  obtain ⟨r, cont, pay⟩ := h.quotes y
  have yaw : Tendsto (inset d z) atTop (𝓝 z) := by
    have v := (tendsto_const_nhds (x := (1:ℚ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (βnonneg (d := d)) βlt)
    unfold inset
    simpa using v.const_mul z
  obtain ⟨n, hn⟩ := (((cont.tendsto _).comp yaw).eventually
    (gt_mem_nhds (lt_add_of_pos_left (r z) e))).exists
  have hn' : r (inset d z n) - r z + 0 < δ := by
    rw [add_zero, sub_lt_iff_lt_add]
    exact hn
  have le : OrdLE s y (D.hi z) (D.hi (inset d z n)) :=
    h.rates.anti (h.flat.zone.symm ▸ t) (h.flat.zone.symm ▸ (inside t n))
      (sub_nonneg.mpr (inset_bounds t.nonneg n).2) false
  refine ⟨n, fun A m w => ?_⟩
  have defect : Tendsto (plateQuote s (D.hi z) (D.hi (inset d z n)) A m) s.U.f (𝓝 0) :=
    le A m w
  have p0 := pay z t A m w
  have p1 := pay (inset d z n) (inside t n) A m w
  rw [h.low] at p0 p1
  filter_upwards [((p1.sub p0).add defect).eventually (ge_mem_nhds hn')] with i hi
  exact (swap h.bal ..).trans_le hi

theorem stage [Fire.GapKit] {x y : Qty} {z}
    (u : Live s.F a x z) (t : Live s.F a y z) :
    Stage s x y (D.hi z) (D.hi z) := by
  choose! n hn using fun δ => h.small t (δ := δ)
  exact .limit (fun _ => D.hi z) (fun δ => D.hi (inset d z (n δ)))
    (fun _ => upTo_self h.bal _ _) hn (fun _ _ => h.inset_stage u t _)

end Fuel

theorem peeling_of_gapKit [Fire.GapKit] : Peeling := by
  intro I s M p b d punch a D _ bal _ ht hs pos _ v x z u y w le k
  let h : Fuel s b punch d a D := ⟨v, bal, ht, hs, pos⟩
  cases k
  · exact h.stage u ⟨w, u.nonneg, u.le.trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => le _) pos.le)⟩
  · change Stage s x y (D.lo z) _
    rw [h.low]
    exact .bot
