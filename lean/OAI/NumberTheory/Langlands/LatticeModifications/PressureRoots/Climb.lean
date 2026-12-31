module

public import OAI.NumberTheory.Langlands.LatticeModifications.Regime

/-!
# Multiple speed regimes

A reader-friendly prescription for flights satisfying the pressure
criterion. Choose any grouping of the chips, arbitrary within-group
exponents (distinct within group & slot), microscope sizes going to
infinity sufficiently separated across groups. Across groups even the
exponents may coincide. Require also displacement side separation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open Filter
open scoped Topology

variable {R : Type} [LinearOrder R] {I : Type}

/-- Higher index means bigger `M`. -/
structure Climb (q : Filter I) (m : R → I → Micro) : Prop where
  large : ∀ a, Tendsto (fun i => (m a i).M) q atTop
  separated : ∀ ⦃a b⦄, a < b →
    Tendsto (fun i => (m a i).lg ^ 2 / (m b i).lg) q (𝓝 0)

def Grouped (A : Badges) (x : Badge → Chip) (g : Badge → R) :=
  ∀ ⦃b c⦄, b ∈ A → c ∈ A → b.slot = c.slot → b ≠ c → g b = g c →
    (x b).expo ≠ (x c).expo

def Earlier (x : Badge → Chip) (g : Badge → R) (b c : Badge) :=
  g c < g b ∨ (g b = g c ∧ (x b).expo < (x c).expo)

/-- Side ratio condition only for the fastest chip in each slot.
We include a margin in terms of `eta` here; one can choose eta
decaying sufficiently slowly (see `choose_margin`). -/
def Spaced (q : Filter I) (A : Badges) (x : Badge → Chip)
    (g : Badge → R) (m : R → I → Micro) :=
  ∀ ⦃z b⦄, b ∈ A.atSlot z →
    (∀ c ∈ A.atSlot z, b ≠ c → Earlier x g b c) →
    ∀ c ∈ A.atSlot z, b ≠ c →
      Tendsto (fun i => (x b).side (m (g b) i) /
        ((x c).side (m (g c) i) * (x c).eta (m (g c) i))) q (𝓝 0)

variable {q : Filter I} {m : R → I → Micro} {g : Badge → R} {A : Badges} {x : Badge → Chip}

lemma Grouped.total (d : Grouped A x g) {b c} (hb : b ∈ A) (hc : c ∈ A)
    (s : b.slot = c.slot) (n : b ≠ c) :
    Earlier x g b c ∨ Earlier x g c b := by
  rcases lt_trichotomy (g b) (g c) with l|e|l
  · exact .inr (.inl l)
  · exact (lt_or_gt_of_ne (d hb hc s n e)).imp (fun h => .inr ⟨e,h⟩) (fun h => .inr ⟨e.symm,h⟩)
  · exact .inl (.inl l)

lemma Climb.flight (h : Climb q m) (d : Grouped A x g) (s : Spaced q A x g m)
    (U : UFrame I) (le : U.f ≤ q) :
    Flight U A x (fun i b => m (g b) i) := by
  have fast {b c} : Earlier x g b c → FasterChip U (x b) (m (g b)) (x c) (m (g c)) := by
    rintro (l|⟨e,f⟩)
    · exact Or.inr ((h.separated l).mono_left le)
    · rw [e]; exact .same f
  refine ⟨fun b _ => (h.large (g b)).mono_left le,
    fun b hb c hc eq ne => (d.total hb hc eq ne).imp fast fast, ⟨?_⟩⟩
  intro z b f c hc ne
  have hb := Badges.mem_atSlot.mp f.1
  have first a (ha : a ∈ A.atSlot z) (n : b ≠ a) : Earlier x g b a := by
    have ta := Badges.mem_atSlot.mp ha
    exact (d.total hb.1 ta.1 (hb.2.trans ta.2.symm) n).resolve_right fun l =>
      (fast l).asymm (f.2 _ ha n.symm)
  exact (s f.1 first _ hc ne.symm).mono_left le

lemma side_vanishes (c : Chip) {p : I → Micro}
    (h : Tendsto (fun i => (p i).M) q atTop) :
    Tendsto (fun i => c.side (p i)) q (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro u le
  have b : BigMicro ⟨u⟩ p := h.mono_left le
  exact squeeze_zero (fun i => by positivity)
    (fun i => (le_div_iff₀ (c.eta_pos _)).mpr
      (mul_le_of_le_one_right (by positivity) (c.eta_le_one _))) (b.thin c)

private lemma step (A : Badges) (x : Badge → Chip) (i n : ℕ) (t : Fin n → Micro) :
    ∃ s : Micro, i ≤ s.M ∧ ∀ j,
      (t j).lg ^ 2 / s.lg ≤ ((i:ℝ)+1)⁻¹ ∧
      ∀ b ∈ A, ∀ c ∈ A,
        (x b).side s / ((x c).side (t j) * (x c).eta (t j)) ≤ ((i:ℝ)+1)⁻¹ := by
  let p (k : ℕ) : Micro := ⟨Real.exp 1 + 1 + k,
    (lt_add_one _).trans_le (le_add_of_nonneg_right (by positivity))⟩
  have h : Tendsto (fun k => (p k).M) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have pos : 0 < ((i:ℝ)+1)⁻¹ := by positivity
  apply Eventually.exists
    (f := map p atTop)
  rw [eventually_map]
  apply Eventually.and (h.eventually (eventually_ge_atTop (i:ℝ)))
  rw [eventually_all]
  intro j
  apply Eventually.and
  · exact ((Real.tendsto_log_atTop.comp h).const_div_atTop _).eventually (ge_mem_nhds pos)
  rw [eventually_all_finset]
  intro b _
  rw [eventually_all_finset]
  intro c _
  have d := (side_vanishes (x b) h).div_const ((x c).side (t j) * (x c).eta (t j))
  rw [zero_div] at d
  exact d.eventually (ge_mem_nhds pos)

/-- Even for arbitrary chips there is a separated speed limit
(assign each chip its own microscope). -/
theorem exists_climb (A : Badges) (x : Badge → Chip) :
    ∃ (g : Badge → ℕ) (m : ℕ → ℕ → Micro),
      Grouped A x g ∧ Climb atTop m ∧ Spaced atTop A x g m := by
  classical
  let e := Fintype.equivFin ↥A
  let g b := if h : b ∈ A then (e ⟨_,h⟩).val else 0
  have inj {b c} (hb : b ∈ A) (hc : c ∈ A) (eq : g b = g c) : b = c := by
    simp only [g,dite_eq_left hb,dite_eq_left hc] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  choose s hs using step A x
  let m (n i : ℕ) := Nat.strongRec (motive := fun _ => Micro)
    (fun n t => s i n (fun j => t _ j.isLt)) n
  have eq n i : m n i = s i n (fun j => m j i) := Nat.strongRec_eq ..
  have lim : Tendsto (fun i : ℕ => ((i:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine ⟨g,m,?_,⟨?_,?_⟩,?_⟩
  · intro b c hb hc _ ne eq
    exact (ne (inj hb hc eq)).elim
  · intro n
    refine tendsto_atTop_mono (fun i => ?_) tendsto_natCast_atTop_atTop
    rw [eq]
    exact (hs ..).1
  · intro a n lt
    refine squeeze_zero (fun i => by positivity) (fun i => ?_) lim
    rw [eq n]
    exact ((hs i n (fun j => m j i)).2 ⟨_,lt⟩).1
  · intro z b tb f c tc ne
    have hb := (Badges.mem_atSlot.mp tb).1
    have hc := (Badges.mem_atSlot.mp tc).1
    have lt := Or.resolve_right (f c tc ne) (fun h => ne (inj hb hc h.1))
    refine squeeze_zero (fun i => by positivity) (fun i => ?_) lim
    rw [eq (g b)]
    exact ((hs i (g b) (fun j => m j i)).2 ⟨_,lt⟩).2 b hb c hc

open Real

/-- Giving a finite family of little-oh conditions (nonnegative),
choose an eta margin tending to zero so slowly they remain little-oh
after dividing by eta. This suffices for `RadiusSchedule` and
the side ratios between fastest and slower chips in the same microscope. -/
lemma choose_margin {J : Type} [Fintype J] (v : J → Micro → ℝ) (nn : ∀ j a, 0 ≤ v j a)
    (t : ∀ j, Tendsto (v j) (comap Micro.M atTop) (𝓝 0)) :
    ∃ eta : Micro → ℝ, (∀ a, a.lg⁻¹ ≤ eta a) ∧ (∀ a, eta a ≤ 1) ∧
      Tendsto eta (comap Micro.M atTop) (𝓝 0) ∧
      ∀ j, Tendsto (fun a => v j a / eta a) (comap Micro.M atTop) (𝓝 0) := by
  let f := comap Micro.M atTop
  let r a := √(∑ j, v j a)
  have rt : Tendsto r f (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ (fun j _ => t j)).sqrt
  let eta (a : Micro) := max a.lg⁻¹ (min 1 (r a))
  have pos a : 0 < eta a :=
    lt_of_lt_of_le (by positivity : 0 < a.lg⁻¹) (le_max_left _ _)
  refine ⟨eta, fun _ => le_max_left _ _, fun a => max_le
    (inv_le_one_of_one_le₀ a.lg_gt.le) (min_le_left ..), ?_, ?_⟩
  · have h : Tendsto Micro.lg f atTop := tendsto_log_atTop.comp tendsto_comap
    simpa using h.inv_tendsto_atTop.max ((tendsto_const_nhds (x := 1)).min rt)
  intro j
  refine squeeze_zero' (.of_forall fun a => div_nonneg (nn j a) (pos a).le) ?_ rt
  filter_upwards [rt.eventually (ge_mem_nhds zero_lt_one)] with a ha
  apply (div_le_iff₀ (pos a)).mpr
  calc
    _ ≤ ∑ i, v i a := Finset.single_le_sum (fun _ _ => nn _ _) (Finset.mem_univ j)
    _ = r a * r a := (mul_self_sqrt (Finset.sum_nonneg (fun _ _ => nn _ _))).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_max_of_le_right (le_min ha le_rfl)) (sqrt_nonneg _)

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
