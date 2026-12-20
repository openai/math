module

public import OAI.NumberTheory.RankCircuits.Frames.Ambient
public import Mathlib.Topology.Algebra.Group.Units

/-!
# A fundamental domain with q-good bases
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix MeasureTheory Topology

variable {n : Type*} [Fintype n] [DecidableEq n]


open scoped Matrix.Norms.Frobenius Borel

def dual (g : GL n ℝ) := star g⁻¹

theorem dual_mul (g k : GL n ℝ) : dual (g*k) = dual g * dual k := by simp [dual]
@[simp] theorem dual_dual (g : GL n ℝ) : dual (dual g) = g := by simp [dual]
@[simp] theorem abdet_dual (g : GL n ℝ) : abdet (dual g) = (abdet g)⁻¹ := by simp [dual]

def thick (g : GL n ℝ) := minSq (gram g)

theorem measurable_dual : Measurable (dual (n := n)) :=
  continuous_id.inv.star.measurable

theorem measurable_thick : Measurable (thick (n := n)) := by
  unfold thick minSq
  apply Measurable.iInf
  intro x
  simp_rw [eval_gram]
  apply Continuous.measurable
  fun_prop

variable [Nonempty n]

theorem thick_zg (g : GL n ℝ) (γ : GL n ℤ) : thick (g * zg γ) = thick g := by
  simp [thick, ← pull_gram]

theorem thick_dual_zg (g : GL n ℝ) (γ : GL n ℤ) :
    thick (dual (g * zg γ)) = thick (dual g) := by
  rw [dual_mul, show dual (zg γ) = zg (star γ⁻¹) from by rw [dual,zg_star,map_inv], thick_zg]

def eligible : Set (GL n ℝ) :=
  {g | thick (dual g) * ‖g.val‖^2 ≤ basisFactor (Fintype.card n) ∧
       thick g * ‖g⁻¹.val‖^2 ≤ basisFactor (Fintype.card n)}

theorem exists_eligible (g : GL n ℝ) : ∃ γ, g * zg γ ∈ eligible := by
  obtain ⟨γ,h⟩ := basis g
  refine ⟨γ, ?_⟩
  simpa only [eligible, Set.mem_ofPred_eq, thick_zg, thick_dual_zg]

section
omit [Nonempty n]

theorem measurable_eligible : MeasurableSet (eligible (n := n)) := by
  have nm := openEmbedding_val (n := n) |>.continuous.norm.measurable
  exact (measurableSet_le ((measurable_thick.comp measurable_dual).mul (nm.pow_const 2))
    measurable_const).inter (measurableSet_le (measurable_thick.mul
      ((nm.comp measurable_inv).pow_const 2)) measurable_const)

def Separated (s : Set (GL n ℝ)) : Prop :=
  ∀ g ∈ s, ∀ γ, g * zg γ ∈ s → γ = 1

theorem exists_windows :
    ∃ U : ℕ → Set (GL n ℝ),
      (∀ i, IsOpen (U i)) ∧ (∀ i, Separated (U i)) ∧ ∀ g, ∃ i, g ∈ U i := by
  obtain ⟨V,o,pre⟩ := closedEmbedding_zg.isInducing.isOpen_iff.mp
    (isOpen_discrete ({1} : Set (GL n ℤ)))
  have one : 1 ∈ V := by
    have : (1 : GL n ℤ) ∈ zg ⁻¹' V := pre.symm ▸ Set.mem_singleton _
    simpa using this
  have loc (g : GL n ℝ) : ∃ U, IsOpen U ∧ Separated U ∧ g ∈ U := by
    obtain ⟨u,v,ou,ov,gu,gv,sub⟩ := isOpen_prod_iff.mp
      (o.preimage (continuous_fst.inv.mul continuous_snd)) g g (by simpa)
    refine ⟨_,ou.inter ov,?_,gu,gv⟩
    intro x hx γ h
    have mem : x⁻¹ * (x * zg γ) ∈ V := @sub (x,x*zg γ) ⟨hx.1,h.2⟩
    have : γ ∈ zg ⁻¹' V := by simpa using mem
    rwa [pre,Set.mem_singleton_iff] at this
  choose W o s m using loc
  obtain ⟨f,c⟩ := isLindelof_univ.indexed_countable_subcover W o
    (fun x _ => Set.mem_iUnion.mpr ⟨_,m x⟩)
  exact ⟨W ∘ f,fun _ => o _,fun _ => s _,fun g => Set.mem_iUnion.mp (c (Set.mem_univ g))⟩
end

structure IsRegion (s : Set (GL n ℝ)) : Prop where
  measurable : MeasurableSet s
  sub : s ⊆ eligible
  sep : Separated s
  cover (g : GL n ℝ) : ∃ γ, g * zg γ ∈ s

theorem exists_region : ∃ s : Set (GL n ℝ), IsRegion s := by
  classical
  obtain ⟨U,o,sep,c⟩ := exists_windows (n := n)
  let V i := U i ∩ eligible
  have m i : MeasurableSet (V i) := (o i).measurableSet.inter measurable_eligible
  refine ⟨⋃ i, (V i ∩ {g | ∀ j, ∀ γ, g * zg γ ∈ V j → i ≤ j}), ?_,?_,?_,?_⟩
  · refine MeasurableSet.iUnion fun i => (m i).inter ?_
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => ?_
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun γ => ?_
    by_cases h : i ≤ j
    · simp [h]
    simp only [h]
    exact ((m j).preimage (measurable_id.mul_const (zg γ))).compl
  · exact Set.iUnion_subset fun i _ h => h.1.2
  · intro g hg γ h
    obtain ⟨i,vi,mi⟩ := Set.mem_iUnion.mp hg
    obtain ⟨j,vj,mj⟩ := Set.mem_iUnion.mp h
    obtain rfl := le_antisymm (mi _ _ vj) (mj i γ⁻¹ (by simpa))
    exact sep _ g vi.1 γ vj.1
  · intro g
    have ex : ∃ i, ∃ γ, g * zg γ ∈ V i := by
      obtain ⟨γ,h⟩ := exists_eligible g
      obtain ⟨i,hi⟩ := c (g * zg γ)
      exact ⟨i,γ,hi,h⟩
    obtain ⟨γ,h⟩ := Nat.find_spec ex
    refine ⟨γ,Set.mem_iUnion.mpr ⟨_, h,?_⟩⟩
    intro j k h'
    exact Nat.find_min' ex (show ∃ δ, g * zg δ ∈ V j from ⟨γ*k,by simpa [← mul_assoc]⟩)

def region : Set (GL n ℝ) := exists_region.choose

theorem isRegion : IsRegion (region (n := n)) := exists_region.choose_spec

def body : Set (GL n ℝ) := region ∩ band
theorem measurable_body : MeasurableSet (body (n := n)) :=
  isRegion.measurable.inter measurable_band

def μ : Measure (GL n ℝ) := vol.restrict body

theorem μ_apply (s : Set (GL n ℝ)) : μ s = vol (s ∩ body) :=
  Measure.restrict_apply' measurable_body

theorem μ_supported : ∀ᵐ g ∂μ, g ∈ body (n := n) :=
  ae_restrict_mem measurable_body

def adjust (g : GL n ℝ) := (isRegion.cover g).choose

def returnTo (g : GL n ℝ) := g * zg (adjust g)
theorem return_eq (g : GL n ℝ) : returnTo g = g * zg (adjust g) := rfl

theorem return_mem (g : GL n ℝ) : returnTo g ∈ region := (isRegion.cover g).choose_spec

theorem unique {g : GL n ℝ} {γ δ} (hγ : g * zg γ ∈ region) (hδ : g * zg δ ∈ region) :
    γ = δ :=
  inv_mul_eq_one.mp (isRegion.sep _ hγ (γ⁻¹*δ) (by simpa [mul_assoc]))

theorem return_of_mem {g : GL n ℝ} {γ} (h : g * zg γ ∈ region) :
    returnTo g = g * zg γ := by rw [return_eq, unique (return_mem g) h]

@[simp] theorem abdet_return (g : GL n ℝ) : abdet (returnTo g) = abdet g := by
  simp [return_eq, abdet_mul]

theorem return_body {g : GL n ℝ} (h : g ∈ band) : returnTo g ∈ body :=
  ⟨return_mem _, by simpa [band] using h⟩

theorem return_preimage (s : Set (GL n ℝ)) :
    returnTo ⁻¹' s = ⋃ γ, (· * zg γ) ⁻¹' (s ∩ region) := by
  ext g
  rw [Set.mem_iUnion, Set.mem_preimage]
  constructor
  · exact fun h => ⟨adjust g,h,return_mem g⟩
  · rintro ⟨γ,h⟩
    rw [return_of_mem h.2]
    exact h.1

theorem measurable_return : Measurable (returnTo (n := n)) := by
  intro s hs
  rw [return_preimage]
  exact MeasurableSet.iUnion fun γ =>
    (hs.inter isRegion.measurable).preimage (measurable_id.mul_const _)

theorem μ_pos : 0 < μ (Set.univ : Set (GL n ℝ)) := by
  rw [μ_apply, Set.univ_inter]
  by_contra! h
  apply (vol_band_pos (n := n)).ne'
  have sub : band ⊆ ⋃ γ : GL n ℤ, (fun g => 1*g*zg γ) ⁻¹' body := by
    simp only [one_mul]
    exact fun g hg => Set.mem_iUnion.mpr ⟨adjust g, return_body hg⟩
  refine measure_mono_null sub (measure_iUnion_null fun γ => ?_)
  rw [vol_preimage abdet_one (abdet_zg _) measurable_body]
  exact nonpos_iff_eq_zero.mp h

theorem preserving {a : GL n ℝ} (ha : abdet a = 1) :
    MeasurePreserving (fun g => returnTo (a*g)) μ μ := by
  have m : Measurable (fun g => returnTo (a*g)) := measurable_return.comp (measurable_id.const_mul a)
  refine ⟨m, ?_⟩
  ext s hs
  rw [Measure.map_apply m hs, μ_apply, μ_apply]
  let F γ (g : GL n ℝ) := a*g*zg γ
  let G γ (g : GL n ℝ) := a⁻¹*g*zg γ⁻¹
  let T γ := (s ∩ body) ∩ G γ ⁻¹' body
  let S γ := F γ ⁻¹' T γ
  have em γ g : g ∈ S γ ↔ F γ g ∈ s ∩ body ∧ g ∈ body := by
    have : G γ (F γ g) = g := by simp [G,F,← mul_assoc]
    exact and_congr Iff.rfl (show G γ (F γ g) ∈ body ↔ _ from by rw [this])
  have e : (fun g => returnTo (a*g)) ⁻¹' s ∩ body = ⋃ γ, S γ := by
    ext g
    rw [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    simp only [em]
    constructor
    · rintro ⟨h,hg⟩
      have b : a*g ∈ band := by simpa [band,abdet_mul,ha] using hg.2
      exact ⟨adjust (a*g), ⟨h,return_body b⟩, hg⟩
    · rintro ⟨γ,⟨h,h'⟩,hg⟩
      rw [return_of_mem h'.1]
      exact ⟨h,hg⟩
  have e' : s ∩ body = ⋃ γ, T γ := by
    apply Set.Subset.antisymm _ (Set.iUnion_subset fun _ _ h => h.1)
    intro g hg
    have b : a⁻¹*g ∈ band := by simpa [band,abdet_mul,ha] using hg.2.2
    refine Set.mem_iUnion.mpr ⟨(adjust (a⁻¹*g))⁻¹,hg,?_⟩
    rw [Set.mem_preimage]
    unfold G
    rw [inv_inv]
    exact return_body b
  have mt γ : MeasurableSet (T γ) :=
    (hs.inter measurable_body).inter (measurable_body.preimage (by unfold G; fun_prop))
  have ms γ : MeasurableSet (S γ) := (mt γ).preimage (by unfold F; fun_prop)
  have dt : Pairwise (Function.onFun Disjoint T) := fun _ _ ne =>
    Set.disjoint_left.mpr fun _ h k => ne (inv_injective (unique h.2.1 k.2.1))
  have ds : Pairwise (Function.onFun Disjoint S) := fun _ _ ne =>
    Set.disjoint_left.mpr fun _ h k => ne (unique h.1.2.1 k.1.2.1)
  rw [e,e', measure_iUnion ds ms, measure_iUnion dt mt]
  exact tsum_congr fun γ => vol_preimage ha (abdet_zg γ) (mt γ)

end OAI.NumberTheory.RankCircuits.Frames
