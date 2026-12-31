module

public import OAI.RepresentationTheory.Langlands.Mirabolic.RS

/-!
# Row tests
-/

@[expose] public section
noncomputable section

open Filter Function Set Topology MeasureTheory
open scoped Matrix

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands

open MGL

abbrev Row (m : ℕ) (K : Type) := Fin m → K

variable {K : Type} [NontriviallyNormedField K] {m : ℕ}

def tests (m : ℕ) (K : Type) [NontriviallyNormedField K] :
    Submodule ℂ (Row m K → ℂ) where
  carrier := {Φ | IsLocallyConstant Φ ∧ HasCompactSupport Φ}
  zero_mem' := ⟨IsLocallyConstant.zero, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨hf.1.comp (c • ·), hf.2.smul_left⟩

lemma tests_lc (Φ : tests m K) : IsLocallyConstant Φ.val := Φ.property.1
lemma tests_compact (Φ : tests m K) : IsCompact (support Φ.val) :=
  Φ.property.2.of_isClosed_subset (isClosed_compl_iff.mpr (tests_lc Φ {0}))
    (subset_tsupport _)

lemma tests_sb (Φ : tests m K) : IsLocalSB Φ.val := .inl Φ.property

lemma mem_tests [IsUltrametricDist K] {Φ : Row m K → ℂ} (h : IsLocalSB Φ) :
    Φ ∈ tests m K :=
  isLocalSB_iff_of_totallyDisconnected.mp h

def testMul (f : Row m K → ℂ) (hf : IsLocallyConstant f) :
    tests m K →ₗ[ℂ] tests m K where
  toFun Φ := ⟨f * Φ.val, hf.mul (tests_lc Φ), Φ.property.2.mul_left⟩
  map_add' Φ Ψ := Subtype.ext (mul_add f Φ.val Ψ.val)
  map_smul' c Φ := Subtype.ext (mul_smul_comm c f Φ.val)

@[simp] lemma testMul_apply (f : Row m K → ℂ) (hf : IsLocallyConstant f) (Φ : tests m K)
    (x : Row m K) :
    (testMul f hf Φ).val x = f x * Φ.val x := rfl

lemma indicator_lc {X : Type*} [TopologicalSpace X] {s : Set X} (h : IsClopen s) :
    IsLocallyConstant (s.indicator (1 : X → ℂ)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ s
  · filter_upwards [h.isOpen.mem_nhds hx] with y hy
    simp [hx,hy]
  · filter_upwards [h.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simp [hx,show y ∉ s from hy]

def testUnit {s : Set (Row m K)} (hc : IsCompact s) (ho : IsOpen s) :
    tests m K :=
  ⟨s.indicator 1, indicator_lc ⟨hc.isClosed,ho⟩,
    .of_support_subset_isCompact hc (by simp)⟩

lemma support_testUnit {s : Set (Row m K)} (hc : IsCompact s) (ho : IsOpen s) :
    support (testUnit hc ho).val = s := by simp [testUnit]

/-- Right action. -/
def act (x : Row m K) (g : MGL m K) : Row m K := x ᵥ* g.val

@[simp] lemma act_one (x : Row m K) : act x 1 = x := Matrix.vecMul_one _
lemma act_act (x : Row m K) (g h : MGL m K) :
    act (act x g) h = act x (g*h) := Matrix.vecMul_vecMul ..

@[fun_prop]
lemma continuous_act {X : Type*} [TopologicalSpace X] {f : X → Row m K} {h : X → MGL m K}
    (hf : Continuous f) (hh : Continuous h) :
    Continuous (fun x => act (f x) (h x)) :=
  hf.matrix_vecMul (Units.continuous_val.comp hh)

def actHomeo (g : MGL m K) : Row m K ≃ₜ Row m K where
  toFun x := act x g
  invFun x := act x g⁻¹
  left_inv x := by simp [act_act]
  right_inv x := by simp [act_act]

def move (g : MGL m K) : tests m K →ₗ[ℂ] tests m K where
  toFun Φ := ⟨Φ.val ∘ actHomeo g,
    (tests_lc Φ).comp_continuous (actHomeo g).continuous,
    Φ.property.2.comp_homeomorph (actHomeo g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma move_apply (g : MGL m K) (Φ : tests m K) (x : Row m K) :
    (move g Φ).val x = Φ.val (act x g) := rfl

@[simp] lemma move_one (Φ : tests m K) : move 1 Φ = Φ :=
  Subtype.ext (funext fun x => by simp)

lemma move_mul (g h : MGL m K) (Φ : tests m K) :
    move (g*h) Φ = move g (move h Φ) :=
  Subtype.ext (funext fun x => by simp [act_act])

lemma smooth_move (Φ : tests m K) :
    ∀ᶠ g in 𝓝 1, move g Φ = Φ := by
  have h : ∀ᶠ g in 𝓝 1, ∀ x ∈ support Φ.val, Φ.val (act x g) = Φ.val x := by
    apply (tests_compact Φ).eventually_forall_of_forall_eventually
    intro x _
    have e : Tendsto (fun z : MGL m K × Row m K => act z.2 z.1) (𝓝 (1,x)) (𝓝 (act x 1)) :=
      (continuous_act continuous_snd continuous_fst).tendsto _
    rw [act_one] at e
    have e' := continuous_snd.tendsto ((1 : MGL m K), x)
    have v := (tests_lc Φ).eventually_eq x
    filter_upwards [e.eventually v, e'.eventually v] with z a b
    exact a.trans b.symm
  have ei := continuous_inv.tendsto (1 : MGL m K)
  rw [inv_one] at ei
  filter_upwards [h, ei.eventually h] with g a b
  apply Subtype.ext
  funext x
  rw [move_apply]
  by_cases hx : Φ.val x = 0
  · by_cases hy : Φ.val (act x g) = 0
    · exact hy.trans hx.symm
    simpa [act_act] using (b _ hy).symm
  exact a _ hx

lemma lc_move (Φ : tests m K) :
    IsLocallyConstant (fun g => move g Φ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have h : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := by
    rw [← inv_mul_cancel g]
    exact (continuous_const.mul continuous_id).tendsto g
  filter_upwards [h.eventually (smooth_move Φ)] with k hk
  rw [← mul_inv_cancel_left g k, move_mul, hk]

section

variable {X : Type*} [TopologicalSpace X]

lemma clopen_glue {C : Set X} (hc : IsCompact C) (P : Set X → Prop) (he : P ∅)
    (hu : ∀ ⦃s t⦄, IsClopen s → IsClopen t → P s → P t → P (s ∪ t))
    (hl : ∀ x ∈ C, ∃ s, IsClopen s ∧ x ∈ s ∧ P s) :
    ∃ s, IsClopen s ∧ C ⊆ s ∧ P s := by
  refine hc.induction_on (p := fun D => ∃ s, IsClopen s ∧ D ⊆ s ∧ P s)
    ⟨∅, isClopen_empty, Subset.rfl, he⟩ ?_ ?_ ?_
  · rintro _ _ h ⟨s,hs,hsub,hp⟩
    exact ⟨s,hs,h.trans hsub,hp⟩
  · rintro _ _ ⟨s,hs,hsub,hp⟩ ⟨t,ht,h't,hpt⟩
    exact ⟨_, hs.union ht, union_subset_union hsub h't, hu hs ht hp hpt⟩
  · intro x hx
    obtain ⟨s,hs,hx,hp⟩ := hl x hx
    exact ⟨s, mem_nhdsWithin_of_mem_nhds (hs.isOpen.mem_nhds hx), s, hs, Subset.rfl, hp⟩

variable [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

lemma get_clopen {x : X} {u} (h : u ∈ 𝓝 x) :
    ∃ s, IsCompact s ∧ IsClopen s ∧ x ∈ s ∧ s ⊆ u := by
  obtain ⟨C,hC,hx⟩ := exists_compact_mem_nhds x
  obtain ⟨s,hs,hx,hsub⟩ :=
    loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.mp (inter_mem hx h)
  change IsClopen s at hs
  exact ⟨s, hC.of_isClosed_subset hs.isClosed (hsub.trans inter_subset_left),
    hs, hx, hsub.trans inter_subset_right⟩

lemma clopen_cover {C : Set X} (hc : IsCompact C) :
    ∃ s, IsCompact s ∧ IsClopen s ∧ C ⊆ s := by
  have h : ∀ x ∈ C, ∃ s, IsClopen s ∧ x ∈ s ∧ IsCompact s := by
    intro x _
    obtain ⟨s,hs,hc,hx,_⟩ := get_clopen (univ_mem (f := 𝓝 x))
    exact ⟨_,hc,hx,hs⟩
  obtain ⟨s,hc,hsub,hs⟩ :=
    clopen_glue hc IsCompact isCompact_empty (fun _ _ _ _ a b => a.union b) h
  exact ⟨_,hs,hc,hsub⟩

end

abbrev Distn (m : ℕ) (K : Type) [NontriviallyNormedField K] :=
  tests m K →ₗ[ℂ] ℂ

variable [LocalFld K] [IsUltrametricDist K]

lemma dist_glue (D : Distn m K) (Φ : tests m K)
    (h : ∀ x ∈ support Φ.val, ∃ u ∈ 𝓝 x, ∀ φ : tests m K, support φ.val ⊆ u → D φ = 0) :
    D Φ = 0 := by
  let P (u : Set (Row m K)) := ∀ φ : tests m K, support φ.val ⊆ u → D φ = 0
  have he : P ∅ := by
    intro φ h
    have : φ = 0 := Subtype.ext (funext fun x => not_ne_iff.mp fun e => h e)
    rw [this,map_zero]
  have hu : ∀ ⦃s t⦄, IsClopen s → IsClopen t → P s → P t → P (s ∪ t) := by
    intro s t hs _ ps pt φ h
    let f := testMul _ (indicator_lc hs) φ
    have a : D f = 0 := by
      apply ps
      intro x hx
      by_contra he
      exact hx (by simp [f,he])
    have b : D (φ - f) = 0 := by
      apply pt
      intro x hx
      change φ.val x - f.val x ≠ 0 at hx
      by_cases hs : x ∈ s
      · exact (hx (by simp [f,hs])).elim
      have hz : φ.val x ≠ 0 := fun e => hx (by simp [f,e])
      exact (show x ∈ s ∨ x ∈ t from h hz).resolve_left hs
    rwa [map_sub,a,sub_zero] at b
  have hl : ∀ x ∈ support Φ.val, ∃ s, IsClopen s ∧ x ∈ s ∧ P s := by
    intro x hx
    obtain ⟨u,hu,p⟩ := h x hx
    obtain ⟨s,_,hs,hx,hsub⟩ := get_clopen hu
    exact ⟨s, hs, hx, fun φ he => p φ (he.trans hsub)⟩
  obtain ⟨s,_,hsub,p⟩ := clopen_glue (tests_compact Φ) P he hu hl
  exact p _ hsub

/-- Geometric facts used in the row method.
`vol` is integration for any additive Haar measure. -/
class Geometry (K : Type) [NontriviallyNormedField K] [LocalFld K] where
  open_last {m : ℕ} : IsOpenMap (lastRow (n := m) (R := K))
  hit {m : ℕ} (x : Row m K) : x ≠ 0 → ∃ g, lastRow g = x
  vol {m : ℕ} : Distn m K
  vol_unit {m : ℕ} {s : Set (Row m K)} (hc : IsCompact s) (ho : IsOpen s) :
    s.Nonempty → vol (testUnit hc ho) ≠ 0
  vol_move {m : ℕ} (g : MGL m K) (Φ : tests m K) :
    vol (move g Φ) = nu (-1) g * vol Φ

end OAI.RepresentationTheory.Langlands.Mirabolic
