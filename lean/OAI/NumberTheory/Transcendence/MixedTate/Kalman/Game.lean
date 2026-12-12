module

public import OAI.NumberTheory.Transcendence.MixedTate.Kalman.Reach

/-!
# A digital winning strategy

Think of eliminating one p-adic digit at a time — not in the full lattice
but in the **reachable module** L, which need not be saturated.

On a layer p^j L / p^(j+1) L, the directions p^j g·e span by definition.
Use a bound on the layer cardinality twice:

* We only need a bounded number of such directions.
* We can arrange (with the required Haar mass) to swing any chosen
  direction into the controllable position p^j e.

Thus if the labels are in the span of k directions, one move puts them
in the span of k−1 (the others in the swung frame).

At the end everything is zero modulo the primary part of the modulus;
the terminal width easily covers the rest.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman

open Matrix Arith Function Submodule


/-! ## Two uses of torsion counting -/

variable {ι : Type} [Fintype ι]

lemma card_by_torsion {m n : ℕ} [NeZero n] (hm : 0 < m) {X : Type} (f : X → ι → ZMod n)
    (hf : Injective f) (ht : ∀ x i, m • f x i = 0) :
    Nat.card X ≤ m ^ Fintype.card ι := by
  let g (x : X) (i : ι) : {a : ZMod n // m • a = 0} := ⟨f x i, ht x i⟩
  refine (Nat.card_le_card_of_injective g (fun x y h =>
    hf (funext fun i => congrArg Subtype.val (congrFun h i)))).trans ?_
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Nat.pow_le_pow_left (IsAddCyclic.card_nsmul_eq_zero_le hm) _

/-- Coloring cosets of mL in L. -/
lemma card_color {m n : ℕ} [NeZero n] (hm : 0 < m)
    (L : Submodule (ZMod n) (ι → ZMod n)) :
    ∃ f : L → Fin (m ^ Fintype.card ι), ∀ x y, f x = f y →
      ∃ z : L, m • z.val = x.val - y.val := by
  let a : L →+ L := nsmulAddMonoidHom m
  let Q := L ⧸ a.range
  have hc : Nat.card Q ≤ m ^ Fintype.card ι := by
    change a.range.index ≤ _
    rw [AddSubgroup.index_range]
    apply card_by_torsion hm (fun x => x.val.val)
    · intro x y h; exact Subtype.ext (Subtype.ext h)
    · intro x i
      exact congrFun (congrArg Subtype.val (show a x.val = 0 from x.prop)) i
  let f (q : Q) := Fin.castLE hc (Finite.equivFin Q q)
  have hf : Injective f := (Fin.castLE_injective hc).comp (Finite.equivFin Q).injective
  refine ⟨fun x => f ↑x, fun x y h => ?_⟩
  obtain ⟨z, hz⟩ := QuotientAddGroup.eq_iff_sub_mem.mp (hf h)
  exact ⟨z, congrArg Subtype.val hz⟩

variable {s : ℕ} {p : Nat.Primes} {K : IntermediateField ℚ ℂ}

def proj (x : ι → ZMod (level s p)) : ι → ZMod (primary s p) :=
  fun i => project s p (x i)

lemma card_null :
    ({x : ι → ZMod (level s p) | proj x = 0} : Set _).ncard ≤ extra s ^ Fintype.card ι := by
  rw [← Nat.card_coe_set_eq]
  apply card_by_torsion (NeZero.pos _) _ Subtype.val_injective
  rintro ⟨x, hx⟩ i
  change extra s • x i = 0
  have h : (x i).cast = (0 : ZMod (primary s p)) := congrFun hx i
  rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h
  rw [← ZMod.natCast_zmod_val (x i), nsmul_eq_mul, mul_comm, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff]
  exact mul_dvd_mul_right h _

/-! ## A covering lemma -/

open MeasureTheory in
open scoped Arith.Often in
lemma often_cover [NumberField K] {n : ℕ} (r : Fin n → GK K)
    {P : Set (GK K)} (hP : IsClopen P) (hc : ∀ g : GK K, ∃ i, r i * g ∈ P) :
    Often ((n * (Module.finrank ℚ K : ℝ))⁻¹) fun g =>
      ∃ hg : g ∈ GK K, (⟨g, hg⟩ : GK K) ∈ P := by
  let S := Subtype.val '' P
  have hS : IsClopen S :=
    ⟨(isClosed_GK K).isClosedEmbedding_subtypeVal.isClosedMap _ hP.1,
      (isOpen_GK K).isOpenEmbedding_subtypeVal.isOpenMap _ hP.2⟩
  have h : (GK K : Set GQ) ⊆ ⋃ i, ((r i : GQ) * ·) ⁻¹' S := by
    intro g hg
    obtain ⟨i, hi⟩ := hc ⟨g, hg⟩
    exact Set.mem_iUnion.mpr ⟨i, _, hi, rfl⟩
  have hmass := (measureReal_mono (μ := haarGQ) h).trans (measureReal_iUnion_fintype_le _)
  rw [Often.mass_subgroup _ (isOpen_GK K), index_GK] at hmass
  simp only [Measure.real_def, measure_preimage_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hmass
  have hn : (0 : ℝ) < n := by obtain ⟨i, -⟩ := hc 1; exact_mod_cast i.pos
  refine ⟨S, hS, ?_, ?_⟩
  · rwa [mul_inv, inv_mul_le_iff₀ hn]
  · rintro _ ⟨g, hg, rfl⟩; exact ⟨g.prop, hg⟩

/-! ## Layers -/

structure Plant (s : ℕ) (p : Nat.Primes) (K : IntermediateField ℚ ℂ)
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  gal : GK K →* GL ι (ZMod (level s p))
  e : ι → ℤ
  continuous : Continuous gal
  mass : Real.exp (-((s:ℝ)^2)) ≤ ((↑(p.val ^ Fintype.card ι) : ℝ) * Module.finrank ℚ K)⁻¹

namespace Plant

variable [DecidableEq ι] (V : Plant s p K ι)
local notation "R" => ZMod (primary s p)
local notation "N" => (p.val ^ Fintype.card ι)

def act (g : GK K) : (ι → R) →ₗ[R] (ι → R) :=
  ((V.gal g).val.map (project s p)).mulVecLin

def impulse : ι → R := fun i => (V.e i : R)

/-- Scaled impulse in a moved frame. -/
def dir (j : ℕ) (g : GK K) : ι → R :=
  ((p.val : R)^j) • V.act g V.impulse

def layer (j : ℕ) : Submodule R (ι → R) :=
  span _ (Set.range (V.dir j))

lemma layer_mem (j : ℕ) (g : GK K) : V.dir j g ∈ V.layer j :=
  subset_span (Set.mem_range_self _)

lemma layer_zero : V.layer 0 = reachable s p K V.gal V.e := by
  unfold layer dir
  simp only [pow_zero, one_smul]
  rfl

lemma layer_last : V.layer (digits s) = ⊥ := by
  have h : (p.val : R) ^ digits s = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  simp [layer, dir, h]

variable (j : ℕ)

lemma dir_next (g : GK K) : (p.val : R) • V.dir j g = V.dir (j+1) g := by
  rw [dir, dir, pow_succ', mul_smul]

lemma layer_next : V.layer (j+1) ≤ V.layer j := by
  apply span_le.mpr
  rintro _ ⟨g, rfl⟩
  rw [← dir_next]
  exact smul_mem _ _ (V.layer_mem j g)

lemma layer_times {x : ι → R} (hx : x ∈ V.layer j) :
    p.val • x ∈ V.layer (j+1) := by
  rw [← Nat.cast_smul_eq_nsmul R]
  have H : V.layer j ≤ (V.layer (j+1)).comap ((p.val : R) • LinearMap.id) := by
    apply span_le.mpr
    rintro _ ⟨g, rfl⟩
    change (p.val : R) • V.dir j g ∈ V.layer (j+1)
    rw [dir_next]
    exact V.layer_mem _ _
  exact H hx

lemma dir_one : V.dir j 1 ∈ R ∙ V.impulse := by
  apply mem_span_singleton.mpr
  exact ⟨(p.val : R)^j, by simp [dir, act]⟩

lemma act_dir (g h : GK K) : V.act g (V.dir j h) = V.dir j (g*h) := by
  rw [dir, dir, map_smul]
  simp [act, Matrix.map_mul]

lemma act_layer (g : GK K) : V.layer j ≤ (V.layer j).comap (V.act g) := by
  apply span_le.mpr
  rintro _ ⟨h, rfl⟩
  change V.act g _ ∈ V.layer j
  rw [act_dir]
  exact V.layer_mem _ _

/-- Represent the orbit directions up to the next layer. -/
lemma representatives :
    ∃ r : Fin N → GK K, ∀ g : GK K, ∃ i, V.dir j g - V.dir j (r i) ∈ V.layer (j+1) := by
  obtain ⟨f, hf⟩ := card_color p.2.pos (V.layer j)
  let x (g : GK K) : V.layer j := ⟨_, V.layer_mem j g⟩
  let c := f ∘ x
  refine ⟨invFun c, fun g => ⟨c g, ?_⟩⟩
  obtain ⟨z, hz⟩ := hf (x g) (x (invFun c (c g))) (invFun_eq (f := c) ⟨g, rfl⟩).symm
  exact hz ▸ V.layer_times j z.prop

lemma continuous_dir : Continuous (V.dir j) := by
  unfold dir act
  refine Continuous.comp (f := V.gal)
    (g := fun g => (p.val : R)^j • (((g.val.map (project s p)).mulVecLin) V.impulse))
    continuous_of_discreteTopology V.continuous

/-- A given direction swings into the controllable position modulo the
next layer. -/
lemma swing [NumberField K] (w : GK K) :
    Often (Real.exp (-((s:ℝ)^2))) fun g => ∃ hg : g ∈ GK K,
      V.act ⟨g, hg⟩ (V.dir j w) - V.dir j 1 ∈ V.layer (j+1) := by
  simp only [act_dir]
  let P := (fun g : GK K => V.dir j (g*w) - V.dir j 1) ⁻¹' (V.layer (j+1) : Set _)
  have hP : IsClopen P :=
    (isClopen_discrete _).preimage
      (((V.continuous_dir j).comp (continuous_id.mul continuous_const)).sub continuous_const)
  -- Cover by the translates indexed by the orbit representatives.
  -- Given g, use the representative for g*w; translating back gets into P.
  obtain ⟨r, hr⟩ := V.representatives j
  refine (often_cover (fun i => (r i)⁻¹) hP ?_).mono V.mass (fun _ => id)
  intro g
  obtain ⟨i, hi⟩ := hr (g*w)
  have h := V.act_layer (j+1) (r i)⁻¹ hi
  rw [mem_comap, map_sub, act_dir, act_dir, inv_mul_cancel, ← mul_assoc] at h
  exact ⟨i, h⟩

/-! ## Packets -/

def Good (d : ℕ) (L : Submodule R (ι → R)) : Prop :=
  Win s p K V.gal V.e d {x | proj x ∈ L}

/-- One step of the game if after swing only an impulse component needs
correcting. Lift its negative coefficient to a natural strictly below
the primary modulus; no control of the label beyond that modulus is needed. -/
lemma extend {d : ℕ} {L : Submodule R (ι → R)}
    (h : Often (Real.exp (-((s:ℝ)^2))) fun g => ∃ hg : g ∈ GK K,
      ∃ L', V.Good d L' ∧ L ≤ (L' ⊔ R ∙ V.impulse).comap (V.act ⟨g, hg⟩)) :
    V.Good (d+1) L := by
  rw [Good, Win]
  apply h.mono le_rfl
  rintro g ⟨hg, L', win, le⟩
  refine ⟨hg, _, win, ?_⟩
  let σ : GK K := ⟨g, hg⟩
  intro x hx
  obtain ⟨y, hy, z, hz, eq⟩ := mem_sup.mp (mem_comap.mp (le hx))
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz
  let c := (-a).val
  have hc : (c : R) = -a := ZMod.natCast_zmod_val _
  have move :
      proj ((V.gal σ).val *ᵥ x + fun i => c * (V.e i : ZMod (level s p))) =
      V.act σ (proj x) + (-a) • V.impulse := by
    funext i
    rw [proj, Pi.add_apply, map_add, RingHom.map_mulVec, map_mul, map_natCast, map_intCast, hc]
    rfl
  rw [show σ = ⟨g, hg⟩ from rfl, ← eq, neg_smul, add_neg_cancel_right] at move
  subst y
  exact ⟨c, (ZMod.val_lt _).le, hy⟩

def packet {k : ℕ} (w : Fin k → GK K) : Submodule R (ι → R) :=
  V.layer (j+1) ⊔ span R (Set.range (V.dir j ∘ w))

lemma base_packet {k : ℕ} (w : Fin k → GK K) : V.layer (j+1) ≤ V.packet j w :=
  le_sup_left

lemma mem_packet {k : ℕ} (w : Fin k → GK K) (i : Fin k) :
    V.dir j (w i) ∈ V.packet j w :=
  mem_sup_right (subset_span ⟨i, rfl⟩)

lemma full_packet : ∃ w : Fin N → GK K, V.layer j = V.packet j w := by
  obtain ⟨w, hw⟩ := V.representatives j
  refine ⟨w, le_antisymm (span_le.mpr ?_) (sup_le (V.layer_next j) (span_le.mpr ?_))⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨i, hi⟩ := hw g
    exact (sub_mem_iff_left _ (V.mem_packet j w i)).mp (V.base_packet j w hi)
  · rintro _ ⟨i, rfl⟩
    exact V.layer_mem _ _

/-- Induction on the packet width. In the step, swing the first direction
to the controllable position and keep the packet of swung remaining directions. -/
lemma from_next [NumberField K] {d : ℕ} (h : V.Good d (V.layer (j+1))) :
    V.Good (d + N) (V.layer j) := by
  suffices hpacket : ∀ k (w : Fin k → GK K), V.Good (d+k) (V.packet j w) by
    obtain ⟨w, hw⟩ := V.full_packet j
    rw [hw]
    exact hpacket N w
  intro k
  induction k with
  | zero => simpa [packet]
  | succ k ih =>
    intro w
    apply V.extend
    apply (V.swing j (w 0)).mono le_rfl
    rintro g ⟨hg, hs⟩
    let σ : GK K := ⟨g, hg⟩
    let w' (i : Fin k) := σ * w i.succ
    refine ⟨hg, _, ih w', sup_le ?_ (span_le.mpr ?_)⟩
    · exact (V.act_layer _ σ).trans (comap_mono ((V.base_packet j w').trans le_sup_left))
    rintro _ ⟨i, rfl⟩
    change V.act σ (V.dir j (w i)) ∈ V.packet j w' ⊔ R ∙ V.impulse
    cases i using Fin.cases with
    | zero =>
      exact mem_sup.mpr ⟨_, V.base_packet j w' hs, _, V.dir_one j, sub_add_cancel ..⟩
    | succ i =>
      rw [act_dir]
      exact mem_sup_left (V.mem_packet j w' i)

lemma finish [NumberField K] (h : extra s ^ Fintype.card ι ≤ lastWidth s) :
    V.Good (digits s * N) (reachable s p K V.gal V.e) := by
  suffices haux : ∀ j ≤ digits s, V.Good ((digits s - j) * N) (V.layer j) by
    simpa [layer_zero] using haux 0 (Nat.zero_le _)
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [layer_last, Nat.sub_self, zero_mul, Good, Win]
    simp only [mem_bot]
    exact card_null.trans h
  | of_succ j hj ih =>
    rw [show digits s - j = digits s - (j+1) + 1 by omega, add_one_mul]
    exact V.from_next _ ih

end Plant

/-! ## Estimates -/

lemma extra_bound {b : ℕ} (hs : 2 ≤ s) (hb : b ≤ s) : extra s ^ b ≤ lastWidth s := by
  rw [extra_def, lastWidth_def]
  have h : 5000 + 1 + 1 ≤ (6000 : ℕ) := by decide
  generalize 5000 = n at h ⊢
  generalize 6000 = m at h ⊢
  have h₂ : 2 ^ (s ^ n) + 1 ≤ 2 ^ (s ^ (n+1)) :=
    Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right hs (Nat.lt_succ_self n))
  calc
    _ ≤ (2 ^ (s ^ (n+1))) ^ s :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) hb).trans (Nat.pow_le_pow_left h₂ _)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) h)

lemma depth_bound {b k : ℕ} {x : ℝ} (hp : p.val ≤ s) (hk : b + k ≤ s)
    (hx : x ≤ Real.exp s ^ k) :
    (↑(p.val ^ b) : ℝ) * x ≤ Real.exp ((s:ℝ)^2) := by
  have hp' : (p.val : ℝ) ≤ Real.exp s :=
    (Nat.cast_le.mpr hp).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [Nat.cast_pow]
  calc
    _ ≤ Real.exp s ^ b * Real.exp s ^ k :=
      mul_le_mul_of_nonneg (pow_le_pow_left₀ (by positivity) hp' _) hx (by positivity)
        (by positivity)
    _ ≤ _ := by
      rw [← pow_add, ← Real.exp_nat_mul, sq]
      gcongr

public theorem ReachLaw.assemblyStep : ReachLaw := by
  filter_upwards [Filter.eventually_ge_atTop 40000] with s hs
  intro p hp K hK hdeg ι _ _ hb gal hg e
  have hb' : Fintype.card ι + 20000 ≤ s := by nlinarith only [hb, hs, sq_nonneg ((Fintype.card ι : ℤ)-1)]
  have mass : Real.exp (-((s:ℝ)^2)) ≤
      ((↑(p.val ^ Fintype.card ι) : ℝ) * Module.finrank ℚ K)⁻¹ := by
    have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
    have := p.2.pos
    rw [Real.exp_neg]
    apply inv_anti₀ (by positivity)
    refine depth_bound (k := 1) hp (by omega) ((Nat.cast_le.mpr hdeg).trans ?_)
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_one]
    conv_rhs => rw [← mul_one (s:ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
  let V : Plant s p K ι := ⟨gal, e, hg, mass⟩
  refine ⟨_, ?_, V.finish (extra_bound (by omega) (by omega))⟩
  rw [Nat.cast_mul, mul_comm]
  apply depth_bound hp hb'
  rw [digits_def, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _

end OAI.NumberTheory.Transcendence.MixedTate.Kalman
