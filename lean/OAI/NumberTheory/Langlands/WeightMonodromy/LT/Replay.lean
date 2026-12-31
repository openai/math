module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Mask
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Signals
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Tape
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Cyclic
import OAI.ArithmeticGeometry.Langlands.Minpoly
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Replayed rows

The minimal-polynomial recurrence puts us in the mask setting.
Throughout we repeat with a trivial index `Unit` so we can use
the tiles API range shape unchanged.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open Word Real Polynomial

/-- Shifts used for masked signals. -/
def step {m : ℕ} (k : ℕ) : Option (Fin m) → ℕ
  | some i => i
  | none => k

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {G : Type} [Group G] [TopologicalSpace G]
  (c : Codec E K) (R : Rows G K) (φ : G) {b n : ℕ}

def lag : ℕ := (minpoly K (R.act φ)).natDegree

def residue (k : ℕ) (i : Fin (lag R φ)) : K :=
  (X ^ k %ₘ minpoly K (R.act φ)).coeff i

omit [LocalFld K] in
theorem residue_norm (k : ℕ) (i : Fin (lag R φ)) : ‖residue R φ k i‖ ≤ 1 :=
  norm_coeff_rem_minpoly_le_one _ (fun _ => (R.norm_act ..).le) _ _

abbrev Marked (n p : ℕ) := Tape R n × (Fin (lag R φ) → Letters K p)

instance : NeZero (lag R φ) :=
  ⟨(minpoly.natDegree_pos (LinearMap.isIntegral _)).ne'⟩

/-- A family of signals: checksum revealed by the front, individual
channels low-cost when interacting with a cheap column. -/
structure Replay (hb : b ≤ n) (k p : ℕ) (L D cost : ℝ) where
  signals (h : G) : Signals (Fin (lag R φ)) (Letters K p) (Tape R n)
  reveal (h x y) :
    (front c R hb).part.same x y → (signals h).ripple x = (signals h).ripple y
  repair (g h : G) (i) :
    CheapWord c (red n (R.coeff (φ ^ step k i * h * g⁻¹))) L (budget L D i) →
    ∃ f : Tape R n → Letters K p, (∀ x y, (erase c R hb g).part.same x y → f x = f y) ∧
      logSize (Set.range fun y => f y - (signals h).dial i y) ≤ cost

local notation "I" => Fin (lag R φ)

private def load (h : G) (y : Tape R n) (i : I) : Word K n :=
  redVec n (R.row (φ ^ (i:ℕ) * h)) ⬝ᵥ y ()

private theorem pick_load (h : G) (k : ℕ) (y : Tape R n) (i : Option I) :
    pick (red n ∘ residue R φ k) (load R φ h y) i =
      redVec n (R.row (φ ^ step k i * h)) ⬝ᵥ y () := by
  cases i with
  | some => rfl
  | none =>
    obtain ⟨v, hv⟩ := exists_redVec (y ())
    refine Red.unique ?_ ((R.row_red _).dot hv)
    rw [step, R.row_shift_sum, sum_dotProduct]
    refine Red.sum (fun i _ => ?_)
    rw [smul_dotProduct, smul_eq_mul]
    exact (red_self (residue_norm ..)).mul ((R.row_red _).dot hv)

private theorem load_congr (hb : b ≤ n) (h : G) (x y : Tape R n)
    (e : (front c R hb).part.same x y) :
    reduce hb ∘ load R φ h x = reduce hb ∘ load R φ h y := by
  have eq (i) : reduce hb (x () i) = reduce hb (y () i) :=
    congrFun (congrFun e ()) _
  funext i
  simp [load, dotProduct, eq]

local notation "ℓ" => (resChar K : ℕ)

private def Liftable (d : ℕ) : Prop :=
  ∀ n (h : G) (i : I), ∃ y : Tape R n, ∀ j : I,
    load R φ h y j = if j = i then (ℓ : Word K n) ^ d else 0

set_option backward.isDefEq.respectTransparency.types false in
private theorem liftable : ∃ d, Liftable R φ d := by
  obtain ⟨C, hC⟩ := R.bounded_dual_shift φ
  have hl : (1:ℝ) < ℓ := by exact_mod_cast (resChar K).prop.one_lt
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt C hl
  refine ⟨d, fun n h i => ?_⟩
  obtain ⟨v, hv, vd⟩ := hC h i
  let u := ((ℓ:K) ^ d) • v
  have ub : ‖u‖ ≤ 1 := by
    rw [show ‖u‖ = _ from norm_smul .., norm_pow, norm_resChar, inv_pow,
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact hv.trans hd.le
  refine ⟨fun _ => redVec n u, fun j => ?_⟩
  refine Red.unique ((R.row_red _).dot (redVec_self ub)) ?_
  unfold u
  rw [dotProduct_smul, vd, smul_eq_mul]
  split <;> split <;> try contradiction
  · rw [mul_one]
    refine Red.pow ?_ _
    simpa using (red_mk (ℓ:integers K) (n := n))
  · rw [mul_zero]
    exact .zero

private theorem make_replay {d} (hl : Liftable R φ d)
    {hb : b ≤ n} {k p : ℕ} {L D cost : ℝ} {j : I}
    {J : Word K b → Letters K p → Prop} (sur : ∀ t, ∃ x, J (ℓ ^ d * x) t)
    (M : Mask c hb (red n ∘ residue R φ k) j _ J L D cost) :
    Nonempty (Replay c R φ hb k p L D cost) := by
  let rip (h : G) (x : Tape R n) := M.ripple (reduce hb ∘ load R φ h x)
  have equip (h) : Equip (rip h) := by
    obtain ⟨y, hy⟩ := hl n h j
    refine .of_translation (fun t => ?_)
    obtain ⟨w, hw⟩ := sur t
    obtain ⟨a, rfl⟩ := reduce_surjective hb w
    refine ⟨a • y, fun x => ?_⟩
    have e i : load R φ h (x + a • y) i = load R φ h x i + load R φ h y i * a := by
      simp [load, dotProduct_add, dotProduct_smul, mul_comm]
    refine M.shift hw _ _ (fun i ih => ?_) ?_
    · simp [e, hy, ih]
    · simp [e, hy]
  refine ⟨⟨fun h => ⟨fun i y => M.dial i (load R φ h y), rip h,
    fun y => M.late _, equip h⟩, ?_, ?_⟩⟩
  · intro h x y e
    exact congrArg M.ripple (load_congr c R φ hb h x y e)
  intro g h i cheap
  have hg := col_prim R (n := n) g
  let T := Tile.word c hb
  let A := T.expose Unit (hg.map T.top)
  let cut (y : Tape R n) := y - A.plug (A.tap y)
  refine ⟨fun y => M.dial i (load R φ h (cut y)), fun x y e => ?_,
    M.cost i cheap (load R φ h) (load R φ h ∘ cut) ?_⟩
  · have eq : cut x = cut y := by
      rwa [erase, Tile.erase_eq T Unit (hg.map T.top), Expose.erase_same] at e
    dsimp only
    rw [eq]
  intro y
  refine ⟨-T.sec (A.tap y ()), ?_, ?_⟩
  · simpa using T.sub_mem_patch 0 (A.tap y ())
  simp only [Function.comp_apply, pick_load, cut, Pi.sub_apply, dotProduct_sub]
  change _ - _ ⬝ᵥ (T.sec (A.tap y ()) • redVec n (R.col g)) = _
  rw [dotProduct_smul, R.dot_red, smul_eq_mul, mul_comm, mul_neg, sub_eq_add_neg]

/-- The deterministic local alternative. -/
theorem collision_or_replay :
    ∃ (C : ℝ) (d : ℕ), 1 ≤ C ∧
    ∀ (k b n : ℕ) (hb : b ≤ n) (_ : d < b) (L D : ℝ),
      0 ≤ L → 0 ≤ D → D + C*b < n * log c.base →
      (∀ j : I, Collision c (red n (residue R φ k j)) (C*b) (D+C*b)) ∨
      Nonempty (Replay c R φ hb k (b-d) L D (absDegree K * (C * (1+L)))) := by
  obtain ⟨d, hd⟩ := liftable R φ
  obtain ⟨C, hC, m⟩ := exists_maskRule c I
  refine ⟨C, d, hC, fun k b n hb hk L D hL hD hs => ?_⟩
  refine or_iff_not_imp_left.mpr (fun h => ?_)
  obtain ⟨j, hj⟩ := not_forall.mp h
  obtain ⟨_, sur, ⟨M⟩⟩ := m b d n hb hk (red n ∘ residue R φ k) j L D hL hD hs hj
  exact make_replay c R φ hd sur M



namespace Replay

variable {c R φ} {hb : b ≤ n} {k p : ℕ} {L D cost : ℝ}
  (r : Replay c R φ hb k p L D cost)

def token (h : G) (i : Option I) : BookPoint (Marked R φ n p) :=
  ((r.signals h).channel i).point

def band (h : G) (s : Finset (Option I)) : BookPoint (Marked R φ n p) :=
  ((r.signals h).band s).point

private theorem letter_energy : log (Nat.card (Letters K p)) = p * bps K := by
  have : NeZero (ℓ ^ p) := ⟨pow_ne_zero _ (resChar K).prop.ne_zero⟩
  unfold Letters bps
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Nat.cast_pow, Nat.cast_pow, log_pow, log_pow]
  ring

lemma token_energy (h : G) (i) : (r.token h i).energy = (p * bps K) := by
  rw [token, Reading.energy_point, Signals.channel_mass, letter_energy]

lemma band_energy (h : G) (s) : (r.band h s).energy = s.card * (p * bps K) := by
  rw [band, Reading.energy_point, Signals.band_mass, letter_energy]

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]
variable (B : Book (Marked R φ n p) X)

lemma band_pair (h : G) :
    B.rate * (p * bps K) ≤ pairing (B.left (front c R hb).point) (B (r.band h Finset.univ)) := by
  rw [pairing_comm]
  convert (r.signals h).pairing_univ B _ (r.reveal h) using 1
  rw [letter_energy]
  rfl

lemma band_insert [DecidableEq (Option I)] (h : G)
    {s : Finset (Option I)} {i} (hi : i ∉ s) :
    B (r.band h (insert i s)) = coneAdd (B (r.token h i)) (B (r.band h s)) := by
  rw [band, (r.signals h).band_insert hi, ← B.add_joint]
  rfl

lemma signal_good (sp : B.Sparse) {g h : G} {i}
    (cheap : CheapWord c (red n (R.coeff (φ ^ step k i * h * g⁻¹))) L (budget L D i)) :
    |pairing (B.left (erase c R hb g).negPoint) (B (r.token h i))| ≤
      B.rate * √(200 * (1 + 2*cost) * (b * bps K)) := by
  obtain ⟨f, hf, he⟩ := r.repair g h i cheap
  rw [pairing_comm, ← erase_energy c R hb g]
  exact (r.signals h).pairing_repair B sp i _ f hf he

lemma signal_bound (hp : p ≤ b) (g h : G) (i) :
    |pairing (B.left (erase c R hb g).negPoint) (B (r.token h i))| ≤
      B.rate * (b * bps K) := by
  apply (abs_pairing_le ..).trans
  have e : _ = _ := Eq.trans (B.left.dist_zero_sq (erase c R hb g).negPoint)
    (congrArg (fun x => B.rate * x) (erase_energy ..))
  rw [← e,sq]
  refine mul_le_mul_of_nonneg_left (le_of_sq_le_sq ?_ dist_nonneg) dist_nonneg
  rw [e,B.dist_zero_sq,r.token_energy]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (bps_pos).le) B.rate_nonneg

end Replay

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
