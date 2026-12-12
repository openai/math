module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Gamma
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite

/-!
# The Γ-extension: grading, degrees and Galois group
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ.Gamma

open Set Filter Topology

open IntermediateField
open scoped Real

open Geo Polynomial

variable {a : ℚ} {d : Degree}

lemma g_mem_L (d) : g d ∈ L :=
  IntermediateField.subset_adjoin _ _ ⟨_, nonpole_pos (arg_pos d), rfl⟩

def oneOver (n : ℕ+) : Degree := (↑(1 / (n:ℚ)))

lemma g_oneOver (n) : g (oneOver n) = z n :=
  g_coe ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast n.prop)⟩

lemma order_oneOver (n) : addOrderOf (oneOver n) = n :=
  AddCircle.addOrderOf_period_div n.prop

lemma killed {n : ℕ+} (h : (n:ℕ) • d=0) : ∃ m : ℕ, d=m • oneOver n := by
  obtain ⟨m, _, rfl⟩ := (AddCircle.nsmul_eq_zero_iff n.prop).mp h
  exact ⟨m, by rw [oneOver, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one, mul_one_div]; rfl⟩

lemma oneOver_rel {n m : ℕ+} (h : (n:ℕ) ∣ (m:ℕ)) :
    ((m:ℕ)/(n:ℕ)) • oneOver m = oneOver n := by
  rw [oneOver, oneOver, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_div h (by positivity)]
  congr 1
  field_simp

lemma of_K {F : IntermediateField K ℂ} {z} (hz : z ∈ K) : z ∈ F :=
  F.algebraMap_mem ⟨z, hz⟩

lemma gamma_mem_of {F : IntermediateField K ℂ} (a : ℚ) (h : g (a : Degree) ∈ F) :
    gamma (a:ℚ) ∈ F := by
  simpa [g_ne] using F.mul_mem (of_K (to_periodField (gamma_div_mem a))) h

lemma z_ne (n) : z n ≠ 0 := g_oneOver n ▸ g_ne _

lemma z_mem (n) : z n ∈ L := g_oneOver n ▸ g_mem_L _

lemma stage_le (n) : stage n ≤ L := (adjoin_simple_le_iff).mpr (z_mem n)

variable [SA.QE]

lemma g_pow (d) : g d ^ addOrderOf d ∈ K := by
  simpa [addOrderOf_nsmul_eq_zero] using to_periodField (pow_div_mem d (addOrderOf d))

lemma stage_mem {n : ℕ+} (h : (n:ℕ) • d=0) : g d ∈ stage n := by
  obtain ⟨k, rfl⟩ := killed h
  have ha : g (oneOver n) ∈ stage n := by
    rw [g_oneOver]; exact mem_adjoin_simple_self _ _
  simpa [g_ne] using (stage n).div_mem (pow_mem ha k)
    (of_K (to_periodField (pow_div_mem (oneOver n) k)))

lemma exists_stage_mem (d) : ∃ n, g d ∈ stage n :=
  ⟨⟨_, addOrder_pos d⟩, stage_mem (addOrderOf_nsmul_eq_zero _)⟩

lemma stage_mono (n m : ℕ+) (h : (n:ℕ) ∣ (m:ℕ)) : stage n ≤ stage m := by
  rw [stage, adjoin_simple_le_iff, ← g_oneOver]
  exact stage_mem (addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rwa [order_oneOver]))

lemma stage_sup : (⨆ n, stage n) = L := by
  refine le_antisymm (iSup_le stage_le) (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨a, _, rfl⟩
  obtain ⟨_, h⟩ := exists_stage_mem a
  exact gamma_mem_of a ((le_iSup stage _) h)

lemma union (x) : x ∈ L ↔ ∃ n, x ∈ stage n := by
  rw [← stage_sup]
  rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed, mem_iUnion]
  · rfl
  · exact fun n m =>
      ⟨n*m, stage_mono _ _ (dvd_mul_right ..), stage_mono _ _ (dvd_mul_left ..)⟩

omit [SA.QE] in
lemma root_mem {x : ℂ} {n : ℕ} (hn : 0 < n) (h : x^n=1) : x ∈ qbar :=
  IsIntegral.of_pow hn (h ▸ isIntegral_one)

lemma stage_pow (n : ℕ+) : z n ^ (n:ℕ) ∈ K := by
  simpa [order_oneOver, g_oneOver] using g_pow (oneOver n)

private def pol (n : ℕ+) : Polynomial K := X^(n:ℕ) - C ⟨_, stage_pow n⟩

private lemma root_set (n : ℕ+) (x : ℂ) :
    x ∈ (pol n).rootSet ℂ ↔ x^(n:ℕ)=z n ^ (n:ℕ) := by
  have : pol n ≠ 0 := (monic_X_pow_sub_C _ n.prop.ne').ne_zero
  rw [mem_rootSet_of_ne this]
  simp [pol, sub_eq_zero]

lemma normal_stage (n) : Normal K (stage n) := by
  have h : stage n = IntermediateField.adjoin K ((pol n).rootSet ℂ) := by
    refine le_antisymm (adjoin_simple_le_iff.mpr
      (IntermediateField.subset_adjoin _ _ ((root_set n _).mpr rfl)))
      (IntermediateField.adjoin_le_iff.mpr ?_)
    intro x hx
    have hr : x / z n ∈ K :=
      K.algebraMap_mem ⟨x / z n, root_mem (n:=(n:ℕ)) n.prop (by rw [div_pow, (root_set _ _).mp hx,
        div_self (pow_ne_zero _ (z_ne n))])⟩
    simpa [z_ne] using (stage n).mul_mem (of_K hr) (mem_adjoin_simple_self _ _)
  rw [h]
  exact Normal.of_isSplittingField (pol n)
    (hFEp := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _))

local instance galois : IsGalois K L := by
  have : Normal K L := by
    rw [← stage_sup]
    exact normal_iSup _ _ stage (h := normal_stage)
  exact ⟨⟩

def G (d : Degree) : L := ⟨g d, g_mem_L d⟩

omit [SA.QE] in
lemma G_ne (d) : G d ≠ 0 := fun h => g_ne d (congrArg Subtype.val h)

omit [SA.QE] in
lemma fixed (σ : GroupGal) {x : L} (h : (x:ℂ) ∈ K) : σ x = x :=
  σ.commutes ⟨x, h⟩

lemma gamma_pow_root (σ : GroupGal) (d) :
    (σ (G d) / G d) ^ addOrderOf d = 1 := by
  rw [div_pow, ← map_pow, fixed σ (g_pow d), div_self (pow_ne_zero _ (G_ne _))]

lemma gamma_root_alg (σ : GroupGal) (d) :
    ((σ (G d) / G d : L) : ℂ) ∈ qbar :=
  root_mem (addOrder_pos d) (congrArg Subtype.val (gamma_pow_root σ d))

def char (d : Degree) : GroupGal →* L where
  toFun σ := σ (G d) / G d
  map_one' := div_self (G_ne d)
  map_mul' σ τ := by
    have h : ((τ (G d) / G d : L) : ℂ) ∈ K := K.algebraMap_mem ⟨_, gamma_root_alg τ d⟩
    rw [← fixed σ h, map_div₀]
    change σ (τ (G d)) / _ = _
    field_simp [G_ne]

lemma char_add (d e) (σ : GroupGal) :
    char (d+e) σ = char d σ * char e σ := by
  have hm : ((G d * G e / G (d+e) : L) : ℂ) ∈ K := to_periodField (mul_div_mem d e)
  have h := fixed σ hm
  rw [map_div₀, map_mul] at h
  change σ (G (d + e)) / G (d + e) = (σ (G d) / G d) * (σ (G e) / G e)
  field_simp [G_ne] at h ⊢
  linear_combination -h

lemma char_nsmul (d) (m : ℕ) (σ : GroupGal) :
    char (m • d) σ = char d σ ^ m := by
  induction m with
  | zero =>
    have : G 0=1 := Subtype.ext g_zero
    simp [char, this]
  | succ m ih => rw [succ_nsmul, char_add, ih, pow_succ]

lemma char_ne (d) (σ : GroupGal) : char d σ ≠ 0 :=
  div_ne_zero (by simpa using G_ne d) (G_ne d)

variable [Lower]

lemma zero_of_char (h : ∀ σ, char d σ = 1) : d=0 := by
  by_contra hd
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (G d)).mpr
    (fun σ => (div_eq_one_iff_eq (G_ne d)).mp (h σ))
  apply Lower.not_mem hd
  rw [← show (x : ℂ) = g d from congrArg Subtype.val hx]
  exact x.prop

lemma char_injective : Function.Injective char := by
  intro d e h
  apply sub_eq_zero.mp
  refine zero_of_char (fun σ => mul_right_cancel₀ (char_ne e σ) ?_)
  rw [← char_add, sub_add_cancel, one_mul, h]

lemma linearIndependent_G : LinearIndependent K G := by
  have h := (linearIndependent_monoidHom GroupGal L).comp char char_injective
  rw [linearIndependent_iff']
  intro s a eq i hi
  refine (smul_eq_zero.mp
    (linearIndependent_iff'.mp h s (fun d => a d • G d) ?_ i hi)).resolve_right (G_ne _)
  · ext1 σ
    have := congrArg σ eq
    simp only [map_sum, map_zero] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    change (a d • G d) * (σ (G d) / G d) = _
    rw [smul_mul_assoc, mul_div_cancel₀ _ (G_ne _)]
    exact (σ.toLinearMap.map_smul _ _).symm

lemma linearIndependent_g : LinearIndependent K g :=
  linearIndependent_G.map' L.val.toLinearMap
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)

omit [SA.QE] [Lower] in
private lemma finite_bound {F E : Type} [Field F] [Field E] [Algebra F E]
    (x : E) {n : ℕ} (hn : 0 < n) (a : F) (e : x^n = algebraMap F E a)
    (f : Fin n → E) (hf : LinearIndependent F f) (hf' : ∀ i, f i ∈ F⟮x⟯) :
    Module.finrank F F⟮x⟯ = n ∧ ∀ y ∈ F⟮x⟯, y ∈ Submodule.span F (range f) := by
  let f' : Fin n → F⟮x⟯ := fun i => ⟨_, hf' i⟩
  have hl : LinearIndependent F f' := .of_comp F⟮x⟯.val.toLinearMap hf
  have pm := monic_X_pow_sub_C a hn.ne'
  have pe : aeval x (X^n - C a)=0 := by simp [e]
  have hi : IsIntegral F x := ⟨_, pm, pe⟩
  have := adjoin.finiteDimensional hi
  have he : Module.finrank F F⟮x⟯ = n := by
    refine le_antisymm ?_ (by simpa using hl.fintype_card_le_finrank)
    rw [adjoin.finrank hi]
    simpa [natDegree_X_pow_sub_C] using natDegree_le_natDegree (minpoly.min _ _ pm pe)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨he, fun y hy => ?_⟩
  change ⟨y, hy⟩ ∈ (Submodule.span F (range f)).comap F⟮x⟯.val.toLinearMap
  rw [show (Submodule.span F (range f)).comap F⟮x⟯.val.toLinearMap = ⊤ from top_unique ?_]
  · exact Submodule.mem_top
  rw [← hl.span_eq_top_of_card_eq_finrank (by simp [he])]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span (mem_range_self i)

lemma finite_span (d) :
    Module.finrank K K⟮g d⟯ = addOrderOf d ∧
    ∀ x ∈ K⟮g d⟯, x ∈ Submodule.span K (range g) := by
  have hs (i : Fin (addOrderOf d)) : g (i.val • d) ∈ K⟮g d⟯ := by
    have ratio : g d ^ i.val / g (i.val • d) ∈ K := to_periodField (pow_div_mem d i)
    simpa [g_ne] using K⟮g d⟯.div_mem (pow_mem (mem_adjoin_simple_self K (g d)) i.val) (of_K ratio)
  let idx (i : Fin (addOrderOf d)) := i.val • d
  have inj : Function.Injective idx := fun i j e =>
    Fin.ext (nsmul_injOn_Iio_addOrderOf i.isLt j.isLt e)
  obtain ⟨h, s⟩ := finite_bound (F := K) (g d) (addOrder_pos d) ⟨_, g_pow d⟩ rfl (g ∘ idx)
    (linearIndependent_g.comp idx inj) hs
  have sub : range (g ∘ idx) ⊆ range g := by
    rintro _ ⟨i, rfl⟩; exact ⟨idx i, rfl⟩
  exact ⟨h, fun x hx => Submodule.span_mono sub (s x hx)⟩

lemma degree (a : ℚ) : Module.finrank K K⟮gamma a⟯ = a.den := by
  have e : K⟮gamma a⟯ = K⟮g a⟯ := by
    rw [le_antisymm_iff, adjoin_simple_le_iff, adjoin_simple_le_iff]
    refine ⟨gamma_mem_of _ (mem_adjoin_simple_self _ _), ?_⟩
    by_cases hp : nonpole a
    · have hm : gamma a / g a ∈ K := to_periodField (gamma_div_mem a)
      simpa [ne_zero_iff.mpr hp] using K⟮gamma a⟯.div_mem
        (mem_adjoin_simple_self K (gamma a)) (of_K hm)
    · simp [nonpole] at hp
      obtain ⟨n, hn⟩ := hp
      have : (a:Degree)=0 := degree_zero_iff.mpr ⟨-(n:ℤ), by simpa⟩
      rw [this, g_zero]
      exact one_mem _
  rw [e, (finite_span _).1, addOrder]

lemma span_G : ⊤ ≤ Submodule.span K (range G) := by
  intro x _
  have hx : (x:ℂ) ∈ Submodule.span K (range g) := by
    obtain ⟨n, hn⟩ := (union _).mp x.prop
    rw [stage, ← g_oneOver] at hn
    exact (finite_span _).2 _ hn
  have eq : L.val.toLinearMap '' range G = range g := by
    rw [← range_comp]; rfl
  rw [← eq, ← Submodule.map_span] at hx
  obtain ⟨y, hy, e⟩ := hx
  rwa [← (Subtype.ext e : y=x)]

lemma grading : HasGrading := by
  refine ⟨Module.Basis.mk linearIndependent_G span_G, ?_⟩
  rw [Module.Basis.coe_mk]
  refine ⟨Subtype.ext g_zero, fun d e => ⟨⟨_, to_periodField (mul_div_mem d e)⟩,
      Subtype.ext (div_mul_cancel₀ _ (g_ne _)).symm⟩,
    fun a => ⟨⟨_, to_periodField (gamma_div_mem a)⟩, (div_mul_cancel₀ _ (g_ne _)).symm⟩⟩

/-! ## Galois limit -/

def ratio (d : Degree) (σ : GroupGal) : qbarˣ :=
  Units.mk0 ⟨(char d σ : ℂ), gamma_root_alg σ d⟩ (fun e =>
    char_ne d σ (Subtype.ext (congrArg (fun x : qbar => (x:ℂ)) e)))

omit [Lower] in
lemma ratio_val (d σ) : ((ratio d σ : qbar):ℂ) = char d σ := rfl

def component (n : ℕ+) : GroupGal →* qbarˣ where
  toFun := ratio (oneOver n)
  map_one' := Units.ext <| Subtype.ext <| congrArg (fun x:L => (x:ℂ)) (map_one (char _))
  map_mul' _ _ := Units.ext <| Subtype.ext <|
    congrArg (fun x:L => (x:ℂ)) (map_mul (char _) _ _)

omit [Lower] in
lemma component_pow (n) (σ) : component n σ ^ (n:ℕ)=1 := by
  have h := gamma_pow_root σ (oneOver n)
  rw [order_oneOver] at h
  exact Units.ext <| Subtype.ext <| congrArg (fun x:L => (x:ℂ)) h

lemma range_component (n) : (component n).range = rootsOfUnity (n:ℕ) qbar := by
  have le : (component n).range ≤ rootsOfUnity (n:ℕ) qbar := by
    rintro _ ⟨σ, rfl⟩
    exact (mem_rootsOfUnity _ _).mpr (component_pow n σ)
  let k := Nat.card (component n).range
  have hk : k • oneOver n = 0 := by
    refine zero_of_char fun σ => ?_
    rw [char_nsmul]
    have e : (⟨component n σ, ⟨σ, rfl⟩⟩ : (component n).range)^k = 1 := pow_card_eq_one'
    exact Subtype.ext (congrArg (fun x : (component n).range => ((x.val : qbar):ℂ)) e)
  have : Finite (component n).range :=
    Finite.of_injective _ (Subgroup.inclusion_injective le)
  refine Subgroup.eq_of_le_of_card_ge le ((card_rootsOfUnity _ _).trans ?_)
  apply Nat.le_of_dvd Nat.card_pos
  simpa only [order_oneOver] using addOrderOf_dvd_of_nsmul_eq_zero hk

omit [Lower] in
lemma component_rel (σ) (m n : ℕ+) (h : (n:ℕ) ∣ (m:ℕ)) :
    component m σ ^ ((m:ℕ)/(n:ℕ)) = component n σ := by
  have he := char_nsmul (oneOver m) ((m:ℕ)/(n:ℕ)) σ
  rw [oneOver_rel h] at he
  exact Units.ext <| Subtype.ext (congrArg (fun x:L => (x:ℂ)) he.symm)

def toLimit : GroupGal →* muLimit where
  toFun σ := ⟨fun n => component n σ, fun n => component_pow n σ, component_rel σ⟩
  map_one' := Subtype.ext (funext fun n => map_one (component n))
  map_mul' _ _ := Subtype.ext (funext fun n => map_mul (component n) _ _)


omit [Lower] in
lemma continuous_component (n) : Continuous (component n) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  have h : ∀ᶠ σ : GroupGal in 𝓝 1, σ (G (oneOver n)) = G (oneOver n) :=
    (stabilizer_isOpen_of_isIntegral _).mem_nhds (one_mem _)
  refine tendsto_const_nhds.congr' (h.mono fun σ hσ => ?_)
  have he : char (oneOver n) σ=1 := (div_eq_one_iff_eq (G_ne _)).mpr hσ
  exact Units.ext <| Subtype.ext (congrArg (fun x:L => (x:ℂ)) he.symm)

lemma surjective_limit : Function.Surjective toLimit := by
  rintro ⟨f, hp, hr⟩
  let fiber (n : ℕ+) := {σ | component n σ = f n}
  have sub (n m : ℕ+) (h : (n:ℕ) ∣ (m:ℕ)) : fiber m ⊆ fiber n := by
    intro σ (hσ : component m σ = f m)
    show component n σ = f n
    rw [← hr m n h, ← component_rel σ m n h, hσ]
  have closed n : IsClosed (fiber n) := isClosed_eq (continuous_component n) continuous_const
  obtain ⟨σ, h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed fiber
    (fun n m => ⟨n*m, sub _ _ (dvd_mul_right ..), sub _ _ (dvd_mul_left ..)⟩)
    (fun n => show f n ∈ (component n).range by rw [range_component, mem_rootsOfUnity]; exact hp n)
    (fun n => (closed n).isCompact) closed
  exact ⟨σ, Subtype.ext (funext (mem_iInter.mp h))⟩

lemma injective_limit : Function.Injective toLimit := by
  rw [injective_iff_map_eq_one]
  intro σ h
  apply AlgEquiv.ext
  intro x
  have hx := span_G (Submodule.mem_top (x := x))
  change σ x = x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, rfl⟩ := hx
    apply (div_eq_one_iff_eq (G_ne d)).mp
    let n : ℕ+ := ⟨_, addOrder_pos d⟩
    have he : char (oneOver n) σ = 1 :=
      Subtype.ext (congrArg (fun y : muLimit => ((y.val n : qbar):ℂ)) h)
    obtain ⟨k, hk⟩ := killed (n := n) (addOrderOf_nsmul_eq_zero d)
    rw [show σ (G d) / G d = char d σ by rfl, hk, char_nsmul, he, one_pow]
  | zero => simp
  | add _ _ _ _ h h' => rw [map_add, h, h']
  | smul a x _ h => exact (σ.toLinearMap.map_smul _ _).trans (congrArg (a • ·) h)

lemma limit : LimitResult := by
  let e := MulEquiv.ofBijective toLimit ⟨injective_limit, surjective_limit⟩
  have hc : Continuous e.toEquiv :=
    continuous_induced_rng.mpr (continuous_pi continuous_component)
  let h := e.toEquiv.toHomeomorphOfContinuousClosed hc hc.isClosedMap
  refine ⟨⟨e, hc, h.symm.continuous⟩, fun σ n hn => ?_⟩
  have e' : (⟨z n, hn⟩ : L) = G (oneOver n) := Subtype.ext (g_oneOver n).symm
  rw [e', ← g_oneOver]
  exact congrArg (fun x:L => (x:ℂ)) (div_mul_cancel₀ _ (G_ne _)).symm

theorem assemblyStepExtension : Result where
  stage_degree n := by rw [stage, ← g_oneOver, (finite_span _).1, order_oneOver]
  stage_mono := stage_mono
  union := union
  galois := galois
  limit := limit
  grading := grading
  degree := degree
  product := product

end OAI.NumberTheory.Transcendence.KZ.Gamma
