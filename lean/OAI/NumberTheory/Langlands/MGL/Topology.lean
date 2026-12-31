module

public import OAI.NumberTheory.Langlands.MGL.AdelicBasic

/-!
# Restricted product topology on adelic GL
-/

@[expose] public section

noncomputable section

open Filter Set Topology Matrix
open scoped RestrictedProduct

namespace OAI.NumberTheory.Langlands.MGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)

section convergence

variable {X : Type*} {l : Filter X} {f : X → MGL n (Adele F)} {g : MGL n (Adele F)}

private lemma eventually_entries_prod (h : Tendsto f l (𝓝 g)) :
    ∀ᶠ p : X × Place F in l ×ˢ cofinite,
      ∀ i j, (eval p.2 (f p.1)).val i j ∈ p.2.ring := by
  simp only [eventually_all]
  intro i j
  have hc : Continuous (fun g : G ↦ g.val i j) := by fun_prop
  exact RestrictedProduct.eventually_prod Place.isOpen_ring ((hc.tendsto g).comp h)

lemma eventually_maxK_prod (h : Tendsto f l (𝓝 g)) :
    ∀ᶠ p : X × Place F in l ×ˢ cofinite, eval p.2 (f p.1) ∈ maxK n p.2.Comp := by
  have hv : ∀ᶠ v : Place F in cofinite, ∃ w : FinPlace F, v = w.toPlace :=
    Place.eventually_iff_finite.mpr (Eventually.of_forall fun w ↦ ⟨w, rfl⟩)
  filter_upwards [eventually_entries_prod h, eventually_entries_prod h.inv,
    tendsto_snd.eventually hv]
  rintro ⟨x, v⟩ hv hv' ⟨w, e⟩

  change v = _ at e
  subst v
  change eval w.toPlace _ ∈ _
  exact mem_maxK_iff.mpr ⟨hv, by rw [← map_inv]; exact hv'⟩

private lemma entries_ring {v : Place F} {a : MGL n v.Comp} (ha : a ∈ maxK n v.Comp)
    (i j : Fin n) : a.val i j ∈ v.ring := by
  cases v with
  | finite v => exact norm_le_one_of_mem_maxK ha i j
  | infinite v => trivial

private lemma tendsto_val (h : ∀ v : Place F,
      Tendsto (fun x ↦ eval v (f x)) l (𝓝 (eval v g)))
    (hk : ∀ᶠ p : X × Place F in l ×ˢ cofinite, eval p.2 (f p.1) ∈ maxK n p.2.Comp) :
    Tendsto (fun x ↦ (f x).val) l (𝓝 g.val) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ RestrictedProduct.tendsto
    (fun v ↦ ?_) (hk.mono fun _ hp ↦ entries_ring hp i j)
  have hc : Continuous (fun a : MGL n v.Comp ↦ a.val i j) := by fun_prop
  exact (hc.tendsto _).comp (h v)

lemma tendsto_adelic_iff :
    Tendsto f l (𝓝 g) ↔
      (∀ v : Place F, Tendsto (fun x ↦ eval v (f x)) l (𝓝 (eval v g))) ∧
      (∀ᶠ p : X × Place F in l ×ˢ cofinite, eval p.2 (f p.1) ∈ maxK n p.2.Comp) := by

  refine ⟨fun h ↦ ⟨fun v ↦ ((continuous_eval v).tendsto _).comp h,
    eventually_maxK_prod h⟩, ?_⟩
  rintro ⟨h, hk⟩
  have hi : Tendsto (fun x ↦ (f x)⁻¹.val) l (𝓝 g⁻¹.val) :=
    tendsto_val (fun v ↦ by simp only [map_inv]; exact (h v).inv)
      (hk.mono fun _ hp ↦ by rw [map_inv]; exact Subgroup.inv_mem _ hp)
  exact Units.isEmbedding_embedProduct.tendsto_nhds_iff.mpr
    ((tendsto_val h hk).prodMk_nhds
      ((MulOpposite.opHomeomorph.continuous.tendsto _).comp hi))

end convergence

variable (n)

/-- Local stage subgroup (whole group at infinity). -/
def stageK : (v : Place F) → Subgroup (MGL n v.Comp)
  | .finite v => maxK n v.Comp
  | .infinite _ => ⊤

lemma isOpen_stageK (v : Place F) : IsOpen (stageK n v : Set (MGL n v.Comp)) := by
  cases v
  · exact isOpen_maxK ..
  · exact isOpen_univ

instance : Fact (∀ v : Place F, IsOpen (stageK n v : Set (MGL n v.Comp))) :=
  ⟨isOpen_stageK n⟩

lemma eventually_stageK :
    ∀ᶠ v : Place F in cofinite, stageK n v = maxK n v.Comp :=
  Place.eventually_iff_finite.mpr (Eventually.of_forall fun _ ↦ rfl)

lemma maxK_le_stageK (v : Place F) : maxK n v.Comp ≤ stageK n v := by
  cases v
  · exact le_rfl
  · exact le_top

variable (F)

abbrev GLRP := Πʳ v : Place F, [MGL n v.Comp, stageK n v]

/-- Adelic GL as a restricted product. -/
def rpEquiv : G ≃ₜ* GLRP n F where
  toFun g := ⟨fun v ↦ eval v g, (eventually_maxK g).mono fun v h ↦ maxK_le_stageK n v h⟩
  invFun x := assemble x (by
    filter_upwards [x.eventually, eventually_stageK n] with v hv e
    rwa [← e])
  left_inv _ := ext_eval fun _ ↦ rfl
  right_inv _ := DFunLike.ext _ _ fun _ ↦ rfl
  map_mul' g h := DFunLike.ext _ _ fun v ↦ map_mul (eval v) g h
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun g ↦ RestrictedProduct.tendsto
      (fun v ↦ (continuous_eval v).tendsto g) ?_
    exact (eventually_maxK_prod (tendsto_id (α := G))).mono fun p h ↦ maxK_le_stageK n p.2 h
  continuous_invFun := by
    refine continuous_iff_continuousAt.mpr fun x ↦ tendsto_adelic_iff.mpr
      ⟨fun v ↦ (RestrictedProduct.continuous_eval v).tendsto x, ?_⟩
    filter_upwards [RestrictedProduct.eventually_nhds_prod (isOpen_stageK n) x,
      tendsto_snd.eventually (eventually_stageK n)] with p hp e
    rw [← e]
    exact hp

variable {n F}

@[simp]
lemma rpEquiv_apply (g : G) (v : Place F) : rpEquiv n F g v = eval v g := rfl

@[simp]
lemma eval_rpEquiv_symm (x : GLRP n F) (v : Place F) :
    eval v ((rpEquiv n F).symm x) = x v := rfl

section boxes

variable {V : ∀ v : Place F, Set (MGL n v.Comp)}

lemma isOpen_box (hV : ∀ v, IsOpen (V v))
    (h : ∀ᶠ v in cofinite, V v = maxK n v.Comp) :
    IsOpen {g : G | ∀ v : Place F, eval v g ∈ V v} :=
  (RestrictedProduct.isOpen_box (isOpen_stageK n) hV (by
    filter_upwards [h, eventually_stageK n] with v hv e
    rw [e]; exact hv)).preimage (rpEquiv n F).continuous

lemma isCompact_box (hV : ∀ v, IsCompact (V v))
    (h : ∀ᶠ v in cofinite, V v ⊆ maxK n v.Comp) :
    IsCompact {g : G | ∀ v : Place F, eval v g ∈ V v} :=
  (rpEquiv n F).toHomeomorph.isClosedEmbedding.isCompact_preimage <|
    RestrictedProduct.isCompact_box hV (by
      filter_upwards [h, eventually_stageK n] with v hv e
      rw [e]; exact hv)

lemma exists_box {g : G} {U : Set G} (h : U ∈ 𝓝 g) :
    ∃ V : ∀ v : Place F, Set (MGL n v.Comp),
      (∀ v, IsOpen (V v)) ∧ (∀ v, eval v g ∈ V v) ∧
      (∀ᶠ v in cofinite, V v = maxK n v.Comp) ∧
      {a : G | ∀ v : Place F, eval v a ∈ V v} ⊆ U := by
  have hp : (rpEquiv n F).symm ⁻¹' U ∈ 𝓝 (rpEquiv n F g) :=
    (rpEquiv n F).symm.continuous.continuousAt (by
      change U ∈ 𝓝 ((rpEquiv n F).symm (rpEquiv n F g)); simpa using h)

  obtain ⟨V, ho, hg, he, hs⟩ := RestrictedProduct.exists_box (isOpen_stageK n) hp
  refine ⟨V, ho, hg, ?_, fun a ha ↦ ?_⟩
  · filter_upwards [he, eventually_stageK n] with v hv e
    rw [← e]; exact hv
  · have hx : (rpEquiv n F).symm (rpEquiv n F a) ∈ U := hs ha
    simpa using hx

lemma eventually_forall_maxK {S : Set G} (hS : IsCompact S) :
    ∀ᶠ v : Place F in cofinite, ∀ g ∈ S, eval v g ∈ maxK n v.Comp := by
  filter_upwards [RestrictedProduct.eventually_forall_mem_of_isCompact (isOpen_stageK n)
    (hS.image (rpEquiv n F).continuous), eventually_stageK n] with v hv e g hg
  rw [← e]
  exact hv _ (mem_image_of_mem (rpEquiv n F) hg)

end boxes

variable (n F)

lemma isCompact_adelK : IsCompact (adelK n F : Set G) :=
  isCompact_box (fun _ ↦ isCompact_maxK ..) (Eventually.of_forall fun _ ↦ Subset.rfl)

instance : CompactSpace (adelK n F) :=
  isCompact_iff_compactSpace.mp (isCompact_adelK n F)

variable {n F}

lemma isClosed_away (s : Set (Place F)) : IsClosed (away n s : Set G) := by
  simp only [away, Subgroup.coe_iInf]
  exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_eval v)

instance (s : Set (Place F)) : LocallyCompactSpace (away n s) :=
  (isClosed_away s).locallyCompactSpace

lemma exists_finset_tail {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ s : Finset (Place F), ∀ g ∈ adelK n F, (∀ v ∈ s, eval v g = 1) → g ∈ U := by
  obtain ⟨V, -, h1, he, hs⟩ := exists_box hU
  have hf := eventually_cofinite.mp he
  refine ⟨hf.toFinset, fun g hg h ↦ hs (fun v ↦ ?_)⟩
  by_cases e : V v = maxK n v.Comp
  · rw [e]
    exact mem_adelK.mp hg v
  · rw [h v (hf.mem_toFinset.mpr e)]
    simpa using h1 v

section truncation

open Classical

/-- Keep only components in a set of places. -/
def cut (s : Set (Place F)) : G →* G where
  toFun g := (rpEquiv n F).symm (RestrictedProduct.mulCut s (rpEquiv n F g))
  map_one' := ext_eval fun v ↦ by simp [RestrictedProduct.mulCut_apply]
  map_mul' _ _ := ext_eval fun v ↦ by
    by_cases h : v ∈ s <;> simp [h]

lemma eval_cut (s : Set (Place F)) (g : G) (v : Place F) :
    eval v (cut s g) = if v ∈ s then eval v g else 1 :=
  RestrictedProduct.mulCut_apply s (rpEquiv n F g) v

@[simp]
lemma eval_cut_of_mem {s : Set (Place F)} (g : G) {v : Place F} (h : v ∈ s) :
    eval v (cut s g) = eval v g := by rw [eval_cut, ite_eq_left h]

@[simp]
lemma eval_cut_of_notMem {s : Set (Place F)} (g : G) {v : Place F} (h : v ∉ s) :
    eval v (cut s g) = 1 := by rw [eval_cut, ite_eq_right h]

@[simp]
lemma cut_empty (g : G) : cut ∅ g = 1 :=
  ext_eval fun _ ↦ by simp

lemma cut_insert {s : Set (Place F)} {v : Place F} (h : v ∉ s) (g : G) :
    cut (insert v s) g = single v (eval v g) * cut s g := by
  refine ext_eval fun w ↦ ?_
  rcases eq_or_ne w v with rfl|hne
  · simp [h]
  · simp [eval_cut, hne]

@[fun_prop]
lemma continuous_cut (s : Set (Place F)) : Continuous (cut s (n := n)) := by
  refine continuous_iff_continuousAt.mpr fun g ↦ tendsto_adelic_iff.mpr ⟨fun v ↦ ?_, ?_⟩
  · by_cases h : v ∈ s
    · simp_rw [eval_cut_of_mem _ h]; exact (continuous_eval v).tendsto g
    · simp_rw [eval_cut_of_notMem _ h]; exact tendsto_const_nhds
  · refine (eventually_maxK_prod tendsto_id).mono fun p hp ↦ ?_
    rw [eval_cut]
    split
    · exact hp
    · exact Subgroup.one_mem _

lemma tendsto_cut (g : G) :
    Tendsto (fun s : Finset (Place F) ↦ cut (s : Set _) g) atTop (𝓝 g) := by
  have h := ((rpEquiv n F).symm.continuous.tendsto _).comp
    (RestrictedProduct.tendsto_mulCut (rpEquiv n F g))
  exact (rpEquiv n F).symm_apply_apply g ▸ h

@[elab_as_elim]
lemma adelic_induction {p : G → Prop} (g : G)
    (hs : ∀ v a, p (single v a))
    (hm : ∀ g g', p g → p g' → p (g * g'))
    (hc : IsClosed {g | p g}) : p g := by
  apply hc.mem_of_tendsto (tendsto_cut g)
  refine Eventually.of_forall fun s ↦ ?_
  change p (cut (s : Set _) g)
  induction s using Finset.induction with
  | empty =>
    rw [Finset.coe_empty, cut_empty]
    simpa using hs Classical.ofNonempty 1
  | @insert v s h ih =>
    rw [Finset.coe_insert, cut_insert h]
    exact hm _ _ (hs _ _) ih

end truncation

lemma isClosedEmbedding_single (v : Place F) :
    IsClosedEmbedding (single v (n := n)) :=
  Function.LeftInverse.isClosedEmbedding (eval_single v) (continuous_eval v) (continuous_single v)

lemma single_commute {v w : Place F} (h : v ≠ w)
    (a : MGL n v.Comp) (b : MGL n w.Comp) :
    Commute (single v a) (single w b) := by
  refine ext_eval fun u ↦ ?_
  rcases eq_or_ne u v with rfl|hu
  · simp [h]
  · simp [hu]

end OAI.NumberTheory.Langlands.MGL
