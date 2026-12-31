module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record
import OAI.NumberTheory.Langlands.TraceSample
import OAI.NumberTheory.Langlands.Panel.PanelNormalize
import OAI.NumberTheory.Langlands.RowsFrame

/-! Starting the recording at prescribed heights. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin
open Real _root_.Filter Vertical Panel
open scoped Topology

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {A : ArrayPair F E}

/-- Ordering two systems by rank. -/
theorem pair_cases {P : Side F E → Side F E → Prop}
    (flip : ∀ s t, P s t → P t s) (h : ∀ A : ArrayPair F E, P (A.s false) (A.s true))
    (s t : Side F E) : P s t := by
  have go (s t : Side F E) (e : t.ι ↪ s.ι) : P s t :=
    h { s := fun | false => s | true => t
        I := s.ι
        seat := fun | false => .refl _ | true => e
        longest := Function.surjective_id }
  rcases le_total (Fintype.card t.ι) (Fintype.card s.ι) with he | he
  · exact go s t (Function.Embedding.nonempty_of_card_le he).some
  · exact flip _ _ (go t s (Function.Embedding.nonempty_of_card_le he).some)

private lemma prep (A : ArrayPair F E) : ∃ k, A.Prepared k := by
  choose k hk using fun q => (A.s q).R.col_frame_basis
  refine ⟨Finset.univ.sup k, fun q => (hk q).mono (Finset.le_sup (Finset.mem_univ _))⟩

private lemma start [BookAPI] (vtx : Vertical.API) (pad : SparsePadding.{0})
    {T l} (h : Challenge (A.s false) (A.s true) T l)
    {f : ℕ → ℕ} (hf : Tendsto f U.f atTop) :
    ∃ R : Record A, R.T = T ∧ R.n =ᶠ[U.f] f ∧ R.sample ∈ l := by
  obtain ⟨C,β,hC,hβ,hit⟩ := h.hit
  have hr : (A.board T).Rich := vtx.rich h.left h.right
  obtain ⟨k,hk⟩ := prep A
  obtain ⟨c,hc,hc'⟩ := hr (k+1)
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and hc')
  let n i := max m (f i)
  have hn : n =ᶠ[U.f] f := (hf.eventually (eventually_ge_atTop m)).mono fun i e => max_eq_right e
  let big (i) := A.Ω (n i) × Book.Pad (A.Ω (n i))
  let : ∀ i, Fintype (big i) := fun i => Fintype.ofFinite _
  choose sh hrate using fun i => (hm (n i) (le_max_left ..)).2
    (big i) _ (speed_pos (hm (n i) (le_max_left ..)).1)
  let S := Session.ofNormal U (rate := speed ∘ n) (Ω := fun i => A.Ω (n i)) fun i =>
    { C := (sh i).C
      D := (sh i).D
      panel := (sh i).panel.left
      X := (sh i).X
      len_X := (sh i).scene.length
      rate_eq := hrate i }
  exact ⟨{
      T := T
      k := k
      c := c
      c_pos := hc
      n := n
      large := hf.congr' hn.symm
      C := C
      β := β
      C_pos := hC
      β_nonneg := hβ
      prep := hk
      S := S
      rate := hrate
      sparse := fun i => sparse_left pad (sh i).panel
      scene := fun i => (sh i).scene
      single := fun i => (sh i).single
      multi := fun i => (sh i).multi }, rfl, hn, hit⟩

private lemma move (S : Set (FinPlace F)) (x c : ℝ) {d} (hd : 0 ≤ d) :
    missingMass S (x + d) c ≤ missingMass S x (c + d) := by
  rw [missingMass_eq_sum, missingMass_eq_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro v hv
    obtain ⟨⟨hl,hr⟩,he⟩ := mem_missingWindow.mp hv
    exact mem_missingWindow.mpr ⟨⟨by linarith, by linarith⟩,he⟩
  · intro v _ _
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast v.one_lt_q.le)) (by positivity)

private lemma speed_nat (n : ℕ) (hn : 0 < n) : speed n * n = (log 2)⁻¹ := by
  have : (n : ℝ) ≠ 0 := by positivity
  rw [speed, mul_inv, mul_assoc, inv_mul_cancel₀ this, mul_one]

private lemma early_top : Tendsto early atTop atTop :=
  (tendsto_pow_atTop (by decide : (8 : ℕ) ≠ 0)).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Windows at fixed nonnegative offsets inherit the same estimates. -/
private lemma heights (R : Record A) (y : ℕ → ℝ)
    (hy : ∀ᶠ i in U.f, early (R.n i) ≤ y i)
    (hs : Tendsto (fun i => speed (R.n i) * y i) U.f (𝓝 0))
    (hm : ∀ d : ℝ, 0 < d → Tendsto (fun i => missingMass R.sample (y i) d) U.f (𝓝 0)) :
    ∀ d : ℝ, 0 ≤ d → R.Height (fun i => y i + d) := by
  intro d hd
  have hs' : Tendsto (fun i => speed (R.n i) * (y i + d)) U.f (𝓝 0) := by
    simpa only [zero_mul, add_zero, ← mul_add] using hs.add (R.slow.mul_const d)
  refine ⟨?_, ?_, hs'⟩
  · filter_upwards [hy, R.large.eventually (eventually_gt_atTop 0),
      hs'.eventually (ge_mem_nhds (inv_pos.mpr log2_pos))] with i hy hi he
    refine ⟨hy.trans (le_add_of_nonneg_right hd), ?_⟩
    apply le_of_mul_le_mul_left _ (speed_pos hi)
    rwa [speed_nat _ hi]
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hm (R.c + d) (add_pos_of_pos_of_nonneg R.c_pos hd))
      (fun i => missingMass_nonneg ..) (fun i => move _ _ _ hd)

private lemma sparse_lower {u : ℕ → ℝ} (hu : Tendsto u U.f atTop) (R : Record A)
    (hn : ∀ᶠ i in U.f, R.n i = ⌈u i ^ 2⌉₊) :
    ∀ᶠ i in U.f, early (R.n i) ≤ u i := by
  have hs : Tendsto (fun i => speed (R.n i) * (early (R.n i) ^ 2 + 1)) U.f (𝓝 0) := by
    simpa [mul_add, early, ← pow_mul, Function.comp_def] using
      ((speed_log_pow (8*2)).comp R.large).add R.slow
  filter_upwards [hn, hu.eventually (eventually_ge_atTop 0), R.large.eventually (eventually_gt_atTop 0),
    hs.eventually (ge_mem_nhds (inv_pos.mpr log2_pos))] with i hn hu hi he
  have h : early (R.n i) ^ 2 + 1 ≤ R.n i :=
    le_of_mul_le_mul_left (by rwa [speed_nat _ hi]) (speed_pos hi)
  have : (R.n i : ℝ) < u i ^ 2 + 1 := hn ▸ Nat.ceil_lt_add_one (sq_nonneg (u i))
  exact le_of_sq_le_sq (by linarith) hu

private lemma sparse_small {u : ℕ → ℝ} (hu : Tendsto u U.f atTop) (R : Record A)
    (hn : ∀ᶠ i in U.f, R.n i = ⌈u i ^ 2⌉₊) :
    Tendsto (fun i => speed (R.n i) * u i) U.f (𝓝 0) := by
  have h := tendsto_const_nhds (x := (log 2)⁻¹) |>.div_atTop hu
  have hp := hu.eventually (eventually_gt_atTop 0)
  have hn' := R.large.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hp, hn'] with i hp hi using mul_nonneg (speed_pos hi).le hp.le
  · filter_upwards [hn, hp, hn'] with i he hp hi
    rw [le_div_iff₀ hp, mul_assoc, ← sq, ← speed_nat _ hi]
    exact mul_le_mul_of_nonneg_left (he.symm ▸ Nat.le_ceil _) (speed_pos hi).le

variable [BookAPI]

theorem sparse_record (vtx : Vertical.API) (pad : SparsePadding.{0})
    {T S u} (h : Challenge (A.s false) (A.s true) T (cofinite ⊓ 𝓟 S))
    (hs : SampleSet S u) :
    ∃ R : Record A, R.T = T ∧ ∀ d : ℝ, 0 ≤ d → R.Height (fun i => u i + d) := by
  have hu := hs.tendsto.mono_left U_top
  have hf : Tendsto (fun i => ⌈u i ^ 2⌉₊) U.f atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hu)
  obtain ⟨R,hrt,hn,hsp⟩ := start vtx pad h hf
  refine ⟨R, hrt, heights R u (sparse_lower hu R hn) (sparse_small hu R hn) ?_⟩
  intro d hd
  have hm : ∀ᶠ v in degreeOne F, v ∈ S → v ∈ R.sample :=
    (inf_le_left : degreeOne F ≤ cofinite) (eventually_inf_principal.mp hsp)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((hs.missing d hd).mono_left U_top)
    (.of_forall fun i => missingMass_nonneg ..)
    (hu.eventually (eventually_missingMass_le hm d))

theorem long_record (vtx : Vertical.API) (pad : SparsePadding.{0})
    {T} (h : Challenge (A.s false) (A.s true) T (degreeOne F)) :
    ∃ R : Record A, R.T = T ∧ ∀ a : ℝ, 1 ≤ a → ∀ d : ℝ, 0 ≤ d →
      R.Height (fun i => a * early (R.n i) + d) := by
  obtain ⟨R,hrt,_,hsp⟩ := start vtx pad h (tendsto_id.mono_left U_top)
  refine ⟨R, hrt, fun a ha => heights R _ ?_ ?_ ?_⟩
  · filter_upwards [((early_top.comp R.large).eventually (eventually_ge_atTop 0))]
      with i hi using le_mul_of_one_le_left hi ha
  · simpa only [Function.comp_def, mul_zero, mul_left_comm a]
      using (speed_early.comp R.large).const_mul a
  · intro d _
    have hy := (early_top.comp R.large).const_mul_atTop (zero_lt_one.trans_le ha)
    exact tendsto_const_nhds.congr' ((hy.eventually (eventually_missingMass_zero hsp d)).mono
      fun i he => he.symm)

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin
