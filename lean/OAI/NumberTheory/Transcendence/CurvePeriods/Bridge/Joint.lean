module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Weyl
public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.MaskCost
public import OAI.NumberTheory.Transcendence.CurvePeriods.Core.Pump

/-!
# Joint clocks on the bend

On the high side of the bridge we must implement a given choice
of scalar and slow-clock operator. We pack both into a joint clock,
forming the desired operator by a Weyl term after translation.

At low, resulting joint operators between particular gauge frames
must be realizable using a resource: the **next** scalar seed,
and some slow-clock space (only slightly larger than the original).
The linear condition `Covered` will let us check such realizability.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Clock Filter MvPolynomial

/-! ## Packing clocks -/

variable {L : ℕ}

section
variable (p : Pace L) (Y : Type)

abbrev K₀ := (aMask p Y).Idx
abbrev K₁ := (cMask p Y).Idx
abbrev Alpha (L : ℕ) (Y : Type) := Alphabet (Samples L) (Cells L) Y
abbrev S₀ := (scalarShape p 0).A
abbrev S₁ := (scalarShape p 0).C
abbrev Key (s : ℕ) := (scalarShape p s).B
abbrev Env [Fintype Y] := (i : Samples L) → Simplex Y ((cMask p Y).total i)
end

variable {p : Pace L} {Y : Type}

def s₀ (k : K₀ p Y) : S₀ p :=
  fun c i ↦ ⟨_, (k.scalar_le i c).trans_lt (Nat.sub_lt (p.D_pos i) Nat.one_pos)⟩

def s₁ (k : K₁ p Y) : S₁ p :=
  fun c i ↦ ⟨_, (k.scalar_le i c).trans_lt (Nat.sub_lt (Dplus_pos p i) Nat.one_pos)⟩

section
variable [Fintype Y]

theorem slow_le {A : StageClock L Y} (k : A.Idx) (i) :
    ∑ y, k.val (.inr y, i) ≤ A.total i := by
  have h := k.total_le i
  rw [totalGrade_eq_sum, Fintype.sum_sum_type] at h
  exact (Nat.le_add_left ..).trans h

def y₀ (k : K₀ p Y) : Env p Y :=
  fun i ↦ ⟨_, (slow_le k i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)⟩

def y₁ (k : K₁ p Y) : Env p Y :=
  fun i ↦ ⟨_, slow_le k i⟩

theorem card_K₀ (p : Pace L) (Y : Type) [Fintype Y] :
    Fintype.card (K₀ p Y) ≤ Fintype.card (S₀ p × Env p Y) := by
  apply Fintype.card_le_of_injective (fun k ↦ (s₀ k, y₀ k))
  intro k k' h
  apply Idx.ext
  apply Finsupp.ext
  rintro ⟨c | y, i⟩
  · exact congrArg (fun z ↦ (z.1 c i).val) h
  · exact congrArg (fun z ↦ (z.2 i).val y) h

theorem card_K₁ (p : Pace L) (Y : Type) [Fintype Y] :
    Fintype.card (K₁ p Y) ≤ Fintype.card (S₁ p × Env p Y) := by
  apply Fintype.card_le_of_injective (fun k ↦ (s₁ k, y₁ k))
  intro k k' h
  apply Idx.ext
  apply Finsupp.ext
  rintro ⟨c | y, i⟩
  · exact congrArg (fun z ↦ (z.1 c i).val) h
  · exact congrArg (fun z ↦ (z.2 i).val y) h

/-- Assemble a joint monomial. -/
def pack (x : Cells L → Samples L → ℕ) (y : Samples L → Y → ℕ) : Alpha L Y →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun
    | (.inl c, i) => x c i
    | (.inr j, i) => y i j

theorem pack_total (x : Cells L → Samples L → ℕ) (y : Samples L → Y → ℕ) (i) :
    totalGrade i (pack x y) = (∑ c, x c i) + ∑ j, y i j := by
  rw [totalGrade_eq_sum, Fintype.sum_sum_type]; rfl

@[simp] theorem pack_inl (x : Cells L → Samples L → ℕ) (y : Samples L → Y → ℕ) (c i) :
    pack x y (.inl c, i) = x c i := rfl

@[simp] theorem pack_inr (x : Cells L → Samples L → ℕ) (y : Samples L → Y → ℕ) (j i) :
    pack x y (.inr j, i) = y i j := rfl

def pack₀ (x : S₀ p) (y : SlowMono p Y) : K₀ p Y where
  val := pack (fun c i ↦ x c i) (fun i ↦ (y i).val)
  mem := by
    rintro i (_|c)
    · rw [grade_none, pack_total, add_comm]
      apply Nat.add_le_add (y i).bound
      simpa [Cells] using Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) ↦ (x c i).isLt.le)
    · exact Nat.le_sub_one_of_lt (x c i).isLt

def pack₁ (x : S₁ p) (y : SlowMono p Y) : K₁ p Y where
  val := pack (fun c i ↦ x c i) (fun i ↦ (y i).val)
  mem := by
    rintro i (_|c)
    · rw [grade_none, pack_total, add_comm]
      apply Nat.add_le_add (y i).bound
      have h : Dplus p i ≤ 3 * p.D i :=
        (Dplus_le p i).trans (Nat.mul_le_mul_right _ (by decide))
      rw [mul_comm 3, mul_assoc]
      simpa [Cells] using Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ (x c i).isLt.le.trans h
    · exact Nat.le_sub_one_of_lt (x c i).isLt

end

/-! ## Splitting the translations -/

abbrev Offsets (L s : ℕ) := Cells L → Offset L s

variable {n : Type} {s : ℕ}

def offsets (o : Key p s) : Offsets L s := fun c ↦ (o c).1

def jump (e : n ↪ Lane L) (ω : Offsets L s) : Jump L s n := fun c j ↦ ω c (e j)

variable [Fintype n]

section
variable (e : n ↪ Lane L)

/-- Payment for unboosted lanes. -/
def slip {R : Type} [CommRing R] (ω : Offsets L s) : Alpha L Y → MvPolynomial (Vars L) R
  | (.inl c, i) => ∑ l ∈ (Finset.univ.map e)ᶜ, ((ω c l).val : MvPolynomial _ R) * X (l, i)
  | (.inr _, _) => 0

theorem map_slip {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (ω : Offsets L s) :
    MvPolynomial.map f ∘ slip (Y := Y) e ω = slip e ω := by
  funext x; rcases x with ⟨c|y,i⟩ <;> simp [slip]

variable (T : Matrix n n ℂ)

/-- Full translation in base. -/
def jog (ω : Offsets L s) : Alpha L Y → Poly L :=
  slip e ω + vector e T (jump e ω)

theorem jog_inl (ω : Offsets L s) (c i) :
    jog (Y := Y) e T ω (.inl c, i) = step (pump e (fun _ ↦ T) ∘ X) (ω c) i := by
  rw [jog, Pi.add_apply, add_comm, slip, vector, step, sum_eq_block_add_off e]
  simp only [Function.comp_apply, pump_X]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  rw [pump_X_off _ _ (by simpa [Set.mem_range] using hl)]

theorem jog_inr (ω : Offsets L s) (y : Y) (i) :
    jog e T ω (.inr y, i) = 0 := zero_add _

theorem replace_jump (ω : Offsets L s) (z : Jump L (s+1) n) :
    ∃ ω' : Offsets L (s+1), slip e ω + vector (Y := Y) e T z = jog e T ω' := by
  let off : Offsets L (s+1) := fun c l ↦ ⟨(ω c l).val, by
    have h : (K L s : ℤ) ≤ K L (s+1) := by exact_mod_cast K_mono L (Nat.le_succ s)
    exact ⟨(neg_le_neg h).trans (ω c l).property.1, (ω c l).property.2.trans h⟩⟩
  let ω' : Offsets L (s+1) := fun c ↦ Function.extend e (z c) (off c)
  have hj : jump e ω' = z := by funext c j; exact e.injective.extend_apply ..
  refine ⟨ω', ?_⟩
  rw [jog, hj, add_left_inj]
  funext x
  rcases x with ⟨c|y,i⟩
  · rw [slip, slip]
    apply Finset.sum_congr rfl
    intro l hl
    have he : ω' c l = off c l := Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hl)
    rw [he]
  · rfl

end

/-! ## Bend orders -/

def fee (p : Pace L) (s : ℕ) (i : Samples L) : ℕ :=
  growth p s i + slowGrowth p i

/-- Room for the operations on both sides of the bridge. -/
structure Room (p : Pace L) (s : ℕ) : Prop where
  scalar (i) : growth p s i < p.D i
  slow (i) : slowGrowth p i ≤ p.D i
  next : fee p s + added p ≤ growth p (s+1)

theorem eventually_room :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ s < depth L, Room p s := by
  have hcost : Tendsto (fun L ↦ (lam L)^3 * (m L : ℝ)^100 + (lam L)^2)
      atTop (nhds 0) := by
    simp only [pow_succ _ 2, mul_assoc (lam _ ^ 2)]
    simpa using (((tendsto_lam.pow 2).mul (lam_small 100)).add (tendsto_lam.pow 2))
  filter_upwards [eventually_growth, tendsto_lam.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hcost.eventually (ge_mem_nhds zero_lt_one)] with L hg hl hc
  filter_upwards [hg, rounded L] with p hg hr s hs
  have hd (t) (ht : t ≤ depth L) (i) : growth p t i < p.D i := by
    refine (hg t ht i).trans_lt ?_
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, hr.extra_eq, ← mul_assoc, Nat.cast_ofNat]
    exact mul_lt_of_lt_one_left (by exact_mod_cast p.D_pos i) (by linarith)
  have hn (i) : growth p s i + slowGrowth p i + added p i ≤ growth p (s+1) i := by
    have ha : (added p i : ℝ) ≤ lam L ^ 4 * p.D i :=
      Nat.floor_le (by positivity)
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_add,
      hr.growth_eq, hr.growth_eq, hr.slowGrowth_eq, slowLen]
    push_cast
    linarith only [ha, mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ lam L ^ 2 * p.D i)]
  refine ⟨hd s hs.le, fun i ↦ ?_, hn⟩
  exact le_trans (le_trans (Nat.le_add_left ..) (Nat.le_add_right ..))
    ((hn i).trans (hd (s+1) hs i).le)

variable [Fintype Y]

namespace Room

variable (h : Room p s) (o : Key p s) (d : SlowOps p Y)

/-- Combined derivative index. -/
def diff (h : Room p s) (o : Key p s) (d : SlowOps p Y) : K₀ p Y :=
  pack₀ (fun c i ↦ ⟨_, ((o c).2 i).deriv_le.trans_lt (h.scalar i)⟩)
    (fun i ↦ ⟨_, (d i).1.bound.trans (slowGrowth_le ..)⟩)

/-- Combined multiplication index. -/
def mon (h : Room p s) (o : Key p s) (d : SlowOps p Y) : K₁ p Y :=
  pack₁ (fun c i ↦ ⟨_, ((o c).2 i).mul_le.trans_lt
    (Nat.add_lt_add_right (((o c).2 i).deriv_le.trans_lt (h.scalar i)) _)⟩)
    (fun i ↦ ⟨_, (d i).2.bound.trans (slowGrowth_le ..)⟩)

theorem ok : WeylOK (fee p s) (h.diff o d) (h.mon o d) where
  bound i c := by
    rw [flag_eq_sum, fee]
    exact Nat.add_le_add ((o c).2 i).deriv_le (d i).1.bound
  rise := by
    rintro i (_|c)
    · simp only [grade_none, diff, mon, pack₀, pack₁, pack_total, cap, aMask, cMask]
      have hs : ∑ c, ((o c).2 i).mul ≤ (∑ c, ((o c).2 i).deriv) + m L * p.D i := by
        have he c := ((o c).2 i).mul_le.trans (Nat.add_le_add_left (extra_le ..) _)
        simpa [Cells, Finset.sum_add_distrib] using Finset.sum_le_sum
          (fun c (_ : c ∈ Finset.univ) ↦ he c)
      have hy : ∑ y, (d i).2.val y ≤ m L * p.D i :=
        (d i).2.bound.trans ((h.slow i).trans (Nat.le_mul_of_pos_left _ (m_pos L)))
      rw [mul_assoc 3]
      omega
    · change ((o c).2 i).mul + (p.D i - 1) ≤
        ((o c).2 i).deriv + (p.D i + extra p i - 1)
      have := ((o c).2 i).mul_le
      have := p.D_pos i
      omega

def knee (h : Room p s) (o : Key p s) (d : SlowOps p Y) :
    Matrix (K₁ p Y) (K₀ p Y) (Poly L) :=
  weyl _ (h.diff o d) (h.mon o d)

theorem filtered : Filtered (fee p s) (h.knee o d) :=
  filtered_weyl (h.ok o d)

end Room

variable (e : n ↪ Lane L) (T : Matrix n n ℂ)

/-- Pumped scalar seed. -/
def raw (p : Pace L) (s : ℕ) (e : n ↪ Lane L) (T : Matrix n n ℂ) :=
  pump e (fun _ ↦ T) ∘ scalar p s

theorem raw_apply (i) :
    raw p s e T i = scalarAt p s (pump e (fun _ ↦ T) ∘ X) i :=
  map_scalarAt (pump e (fun _ ↦ T)).toRingHom p s X i

namespace Room

def swing (h : Room p s) (e : n ↪ Lane L) (T : Matrix n n ℂ) (o : Key p s) (d : SlowOps p Y) :
    Matrix (K₁ p Y) (K₀ p Y) (Poly L) :=
  h.knee o d * (aMask p Y).shift (jog e T (offsets o))

theorem high (h : Room p s) (o : Key p s) (d : SlowOps p Y) (a c y z) :
    h.swing e T o d (pack₁ c z) (pack₀ a y) = raw p s e T ((), a, o, c) * Seed.slow d z y := by
  rw [swing, knee, weyl_shift_apply, Fintype.prod_prod_type, Fintype.prod_sum_type, raw_apply]
  simp only [jog_inl, jog_inr]
  exact congrArg (_ * ·) Finset.prod_comm

end Room

/-! ## Recovering with the next scalar register -/

/-- Obtainable from the scalar seed in the indicated stage and free
maps indexed by enlarged slow clocks. -/
def Covered (e : n ↪ Lane L) (T : Matrix n n ℂ) (s : ℕ)
    (F : Matrix (K₁ p Y) (K₀ p Y) (Poly L)) : Prop :=
  ∃ u : Env p Y → Env p Y → Key p s → Poly L,
    ∀ k' k, F k' k = ∑ o, u (y₁ k') (y₀ k) o * raw p s e T ((), s₀ k, o, s₁ k')

namespace Covered

variable {e T} {F G : Matrix (K₁ p Y) (K₀ p Y) (Poly L)}

theorem zero : Covered e T s (0 : Matrix (K₁ p Y) (K₀ p Y) (Poly L)) :=
  ⟨fun _ _ _ ↦ 0, by simp⟩

theorem add (h : Covered e T s F) (h' : Covered e T s G) : Covered e T s (F + G) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  exact ⟨u + v, by simp [hu, hv, add_mul, Finset.sum_add_distrib]⟩

theorem sum {ι : Type*} {w : Finset ι} {f : ι → Matrix (K₁ p Y) (K₀ p Y) (Poly L)}
    (h : ∀ i ∈ w, Covered e T s (f i)) : Covered e T s (∑ i ∈ w, f i) :=
  Finset.sum_induction _ (Covered e T s) (fun _ _ ↦ add) zero h

theorem smul (h : Covered e T s F) (c : Poly L) : Covered e T s (c • F) := by
  obtain ⟨u, hu⟩ := h
  exact ⟨c • u, by simp [hu, Finset.mul_sum, mul_assoc]⟩

variable (e T)

theorem single (o : Key p s) (d : Env p Y → Env p Y → Poly L)
    (h : ∀ k' k, F k' k = raw p s e T ((), s₀ k, o, s₁ k') * d (y₁ k') (y₀ k)) :
    Covered e T s F := by
  classical
  refine ⟨fun y z j ↦ if j = o then d y z else 0, fun k' k ↦ ?_⟩
  rw [h, mul_comm]
  simp [ite_mul]

theorem term {a : K₀ p Y} {b : K₁ p Y} (h : WeylOK (growth p s) a b) (ω : Offsets L s) :
    Covered e T s (weyl _ a b * (aMask p Y).shift (jog e T ω)) := by
  let ord (c i) : Orders (growth p s i) (extra p i) :=
    { deriv := a.val (.inl c, i)
      mul := b.val (.inl c, i)
      deriv_le := by
        apply le_trans _ (h.bound i c)
        rw [flag_eq_sum]
        exact Nat.le_add_right ..
      mul_le := by
        have hr : b.val (.inl c, i) + (p.D i - 1) ≤
            a.val (.inl c, i) + (p.D i + extra p i - 1) := h.rise i (some c)
        omega }
  apply single _ _ (fun c ↦ (ω c, ord c)) (fun y z ↦ ∏ j, ∏ i,
    op 0 (a.val (.inr j, i)) (b.val (.inr j, i)) ((y i).val j) ((z i).val j))
  intro k' k
  rw [weyl_shift_apply, Fintype.prod_prod_type, Fintype.prod_sum_type, raw_apply]
  simp only [jog_inl, jog_inr]
  rfl

theorem of_filtered (h : Filtered (growth p s) F) (ω : Offsets L s) :
    Covered e T s (F * (aMask p Y).shift (jog e T ω)) := by
  rw [← sum_weyl h.rise]
  simp only [Matrix.sum_mul, Matrix.smul_mul]
  refine sum fun a _ ↦ sum fun b _ ↦ ?_
  by_cases hz : weylCoeff F a b = 0
  · rw [hz, zero_smul]; exact zero
  · exact (term _ _ (h.ok hz) ω).smul _

end Covered

/-! ## Local gauge alignment

We pay a fixed toll for unboosted lanes in any embedded protocol.
After this translation apply a filtered operator, ending the bend on
the output mask. Express this transition `cross` between the gauge
frames selected before and after the move.

At high, the filtered operator is chosen to recover the target
exactly between frames. At low we only need filteredness and obtain
coverage, including the extra operator from low exchange.
-/

/-- Fixed toll within a protocol. -/
def toll (R : Type) [CommRing R] (p : Pace L) (Y : Type) [Fintype Y]
    (e : n ↪ Lane L) (ω : Offsets L s) :
    Matrix (K₀ p Y) (K₀ p Y) (MvPolynomial (Vars L) R) :=
  (aMask p Y).shift (slip e ω)

theorem toll_map {R S : Type} [CommRing R] [CommRing S] (p : Pace L) (Y : Type) [Fintype Y]
    (e : n ↪ Lane L) (ω : Offsets L s) (f : R →+* S) :
    (toll R p Y e ω).map (MvPolynomial.map f) = toll S p Y e ω := by
  rw [toll, shift_map, map_slip, toll]

variable [DecidableEq Y]

def cross (e : n ↪ Lane L) (ω : Offsets L s) (W : Matrix (K₁ p Y) (K₀ p Y) (Poly L))
    (G' G : StageGauge L Y) : Matrix (K₁ p Y) (K₀ p Y) (Poly L) :=
  G'.back (cMask p Y) * W * toll ℂ p Y e ω * G.g (aMask p Y)

variable {e T} {t : Tiles} {G : t.Pos → StageGauge L Y} {x x' : t.Pos}

theorem Displaces.cross_eq {s' : ℕ} {z : Jump L s' n}
    (h : Displaces t p G x x' e T z) (ω : Offsets L s) (W : Matrix (K₁ p Y) (K₀ p Y) (Poly L)) :
    cross e ω W (G x') (G x) =
      ((G x').back (cMask p Y) * W * (G x').g (aMask p Y)) *
        (aMask p Y).shift (slip e ω + vector e T z) := by
  have hc := ((G x).comm_shift (aMask p Y) (v := slip e ω) (fun _ _ ↦ rfl))
  rw [cross, Matrix.mul_assoc, toll, ← hc, h]
  simp only [Matrix.mul_assoc, shift_mul]
  rw [add_comm]

namespace Room

def coat (h : Room p s) (o : Key p s) (d : SlowOps p Y) (G : StageGauge L Y) :
    Matrix (K₁ p Y) (K₀ p Y) (Poly L) :=
  G.g (cMask p Y) * h.knee o d * G.back (aMask p Y)

theorem filtered_coat (h : Room p s) (o : Key p s) (d : SlowOps p Y) (G : StageGauge L Y) :
    Filtered (fee p s) (h.coat o d G) :=
  G.conj (h.filtered o d)

theorem high_cross (h : Room p s) {o : Key p s} (d : SlowOps p Y)
    (hmove : Displaces t p G x x' e T (jump e (offsets o))) :
    cross e (offsets o) (h.coat o d (G x')) (G x') (G x) = h.swing e T o d := by
  rw [hmove.cross_eq, coat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Gauge.back_g, Matrix.one_mul,
    Matrix.mul_assoc (h.knee o d), Gauge.back_g, Matrix.mul_one]
  rfl

theorem low_cross (h : Room p s) (ω : Offsets L s) {W : Matrix (K₁ p Y) (K₀ p Y) (Poly L)}
    {F : Matrix (K₀ p Y) (K₀ p Y) (Poly L)}
    (hW : Filtered (fee p s) W) (hF : Filtered (added p) F)
    (hmove : ∃ z : Jump L (s+1) n, Displaces t p G x x' e T z) :
    Covered e T (s+1) (cross e ω W (G x') (G x) * F) := by
  obtain ⟨z, hz⟩ := hmove
  obtain ⟨ω', he⟩ := replace_jump (Y := Y) e T ω z
  rw [hz.cross_eq, he, Matrix.mul_assoc, ← center_mul_shift, ← Matrix.mul_assoc]
  exact Covered.of_filtered _ _ ((((G x').back_conj hW).mul (hF.center _)).mono h.next) ω'

end Room
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
