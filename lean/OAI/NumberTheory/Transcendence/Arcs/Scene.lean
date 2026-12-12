module

public import OAI.NumberTheory.Transcendence.Arcs.BlockPairing
public import OAI.NumberTheory.Transcendence.Arcs.OrbitSpaceMetric
public import OAI.NumberTheory.Transcendence.Arcs.Radius
public import OAI.NumberTheory.Transcendence.Arcs.Row
public import Mathlib.Topology.IsLocalHomeomorph

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arcs

open OAI.NumberTheory.Transcendence.SL2 Matrix
open Filter Set Function Topology
open scoped Matrix.Norms.Elementwise

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]

/-- Setting for expanding-arcs dynamics (see module docstring). -/
structure Scene (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] where
  Marked : Type
  Γ : Type
  [metric : MetricSpace Marked]
  [meas : MeasurableSpace Marked]
  [borel : BorelSpace Marked]
  [second : SecondCountableTopology Marked]
  [group : Group Γ]
  [countable : Countable Γ]
  [deck : MulAction Γ Marked]
  [multi : MulAction (I → G) Marked]
  [radial : MulAction (I → Radius) Marked]
  [deck_iso : IsIsometricSMul Γ Marked]
  [deck_proper : ProperlyDiscontinuousSMul Γ Marked]
  [multi_cont : ContinuousSMul (I → G) Marked]
  [radial_cont : ContinuousSMul (I → Radius) Marked]
  [comm_deck_multi : SMulCommClass Γ (I → G) Marked]
  [comm_deck_radial : SMulCommClass Γ (I → Radius) Marked]
  [comm_multi_radial : SMulCommClass (I → G) (I → Radius) Marked]
  free (γ : Γ) (x : Marked) : γ • x = x → γ = 1

  ω : BlockPairing ι I
  V : Submodule ℂ (ι → ℂ)
  real_V : RealSubspace V
  split_V : ω.Splits V
  radical_V : ∀ u ∈ V, (∀ v ∈ V, ω.bilin u v = 0) → u ∈ ω.rad
  int_ω (j k) : ∃ n : ℤ, ω.mat j k = n

  p : Marked → ι → ℂ
  p_mem (x) : p x ∈ V
  local_p : IsLocalHomeomorph (fun x => (⟨p x, p_mem x⟩ : V))
  positive (x i) : 0 < ω.areas (p x) i

  ρ : Γ →* Matrix ι ι ℂ
  int_ρ (γ j k) : ∃ n : ℤ, ρ γ j k = n
  aligned_ρ (γ) : ω.Aligned (ρ γ)
  bilin_ρ (γ u v) : ω.bilin (ρ γ *ᵥ u) (ρ γ *ᵥ v) = ω.bilin u v
  fix_rad (γ) : ∀ u ∈ ω.rad, ρ γ *ᵥ u = u
  ρ_mem (γ) {u} : u ∈ V → ρ γ *ᵥ u ∈ V
  p_deck (γ : Γ) (x) : p (γ • x) = ρ γ *ᵥ p x
  p_multi (g : I → G) (x) : p (g • x) = ω.rows g (p x)
  p_radial (r : I → Radius) (x) :
    p (r • x) = ω.scale (fun i => ((r i : ℝ) : ℂ)) (p x)

  bilip (x : Marked) : ∃ U ∈ 𝓝 x, ∃ C : ℝ, 0 < C ∧ ∀ y ∈ U, ∀ z ∈ U,
    dist (p y) (p z) ≤ C * dist y z ∧ dist y z ≤ C * dist (p y) (p z)
  distortion' (g : G) (x y : Marked) :
    dist ((fun _ : I => g) • x) ((fun _ : I => g) • y) ≤ stretch g ^ 2 * dist x y
  displacement' : ∃ C : ℝ, 0 < C ∧ ∀ (g : G) (x : Marked),
    dist ((fun _ : I => g) • x) x ≤ C * dist g 1

  agy : Marked → Seminorm ℂ (ι → ℂ)
  agy_pos (x) {u} : u ≠ 0 → 0 < agy x u
  continuous_agy : Continuous (fun t : Marked × (ι → ℂ) => agy t.1 t.2)
  agy_deck (γ : Γ) (x u) : agy (γ • x) (ρ γ *ᵥ u) = agy x u
  agy_stretch' (g : G) (x u) : agy ((fun _ : I => g) • x) u ≤ stretch g * agy x u

namespace Scene

attribute [instance] metric meas borel second group countable deck multi radial deck_iso
  deck_proper multi_cont radial_cont comm_deck_multi comm_deck_radial comm_multi_radial

variable (S : Scene ι I)


/-! ### Diagonal actions -/

instance : MulAction G S.Marked :=
  MulAction.compHom _ (MonoidHom.pi (I := I) (fun _ => MonoidHom.id G))

instance : ContinuousSMul G S.Marked where
  continuous_smul := by
    change Continuous fun z : G × S.Marked => (fun _ : I => z.1) • z.2
    fun_prop

instance : MulAction Radius S.Marked :=
  MulAction.compHom _ (MonoidHom.pi (I := I) (fun _ => MonoidHom.id Radius))

instance : ContinuousSMul Radius S.Marked where
  continuous_smul := by
    change Continuous fun z : Radius × S.Marked => (fun _ : I => z.1) • z.2
    fun_prop

instance : SMulCommClass (I → G) S.Γ S.Marked := .symm ..
instance : SMulCommClass (I → Radius) S.Γ S.Marked := .symm ..
instance : SMulCommClass S.Γ G S.Marked :=
  ⟨fun a b => smul_comm a (fun _ : I => b)⟩
instance : SMulCommClass G S.Γ S.Marked := .symm ..
instance : SMulCommClass S.Γ Radius S.Marked :=
  ⟨fun a b => smul_comm a (fun _ : I => b)⟩
instance : SMulCommClass Radius S.Γ S.Marked := .symm ..
instance : SMulCommClass (I → Radius) (I → G) S.Marked := .symm ..
instance : SMulCommClass (I → G) Radius S.Marked :=
  ⟨fun a b => smul_comm a (fun _ : I => b)⟩
instance : SMulCommClass Radius (I → G) S.Marked := .symm ..
instance : SMulCommClass (I → Radius) G S.Marked :=
  ⟨fun a b => smul_comm a (fun _ : I => b)⟩
instance : SMulCommClass G (I → Radius) S.Marked := .symm ..
instance : SMulCommClass (I → Radius) Radius S.Marked :=
  ⟨fun a b => smul_comm a (fun _ : I => b)⟩
instance : SMulCommClass Radius (I → Radius) S.Marked := .symm ..
instance : SMulCommClass G Radius S.Marked :=
  ⟨fun a b => smul_comm (fun _ : I => a) (fun _ : I => b)⟩
instance : SMulCommClass Radius G S.Marked := .symm ..

@[simp] lemma p_smul (g : G) (x) : S.p (g • x) = rowAct g (S.p x) :=
  S.p_multi (fun _ => g) x

@[simp] lemma p_scale (r : Radius) (x) : S.p (r • x) = (r : ℝ) • S.p x := by
  change S.p ((fun _ : I => r) • x) = _
  rw [p_radial, Blocks.scale_const, Complex.coe_smul]

attribute [simp] p_deck p_multi p_radial agy_deck

lemma distortion (g : G) (x y : S.Marked) :
    dist (g • x) (g • y) ≤ stretch g ^ 2 * dist x y := S.distortion' ..

lemma displacement : ∃ C : ℝ, 0 < C ∧ ∀ (g : G) (x : S.Marked),
    dist (g • x) x ≤ C * dist g 1 := S.displacement'

lemma agy_stretch (g : G) (x u) : S.agy (g • x) u ≤ stretch g * S.agy x u :=
  S.agy_stretch' ..

/-! ### Periods -/

def pSub (x : S.Marked) : S.V := ⟨S.p x, S.p_mem x⟩

@[simp] lemma coe_pSub (x) : S.pSub x = (S.p x : ι → ℂ) := rfl

lemma local_pSub : IsLocalHomeomorph S.pSub := S.local_p
@[fun_prop] lemma continuous_pSub : Continuous S.pSub := S.local_pSub.continuous
@[fun_prop] lemma continuous_p : Continuous S.p := S.continuous_pSub.subtype_val

lemma lc_of_local {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space A] [LocallyCompactSpace B] {f : A → B} (h : IsLocalHomeomorph f) :
    LocallyCompactSpace A := by
  have : WeaklyLocallyCompactSpace A := by
    constructor; intro a
    obtain ⟨e, ha, _⟩ := h a
    have := e.open_target.locallyCompactSpace
    have := e.toHomeomorphSourceTarget.isOpenEmbedding.locallyCompactSpace
    obtain ⟨K, hK, haK⟩ := exists_compact_mem_nhds (⟨a, ha⟩ : e.source)
    exact ⟨_, hK.image continuous_subtype_val,
      e.open_source.isOpenMap_subtype_val.image_mem_nhds haK⟩
  infer_instance

instance : LocallyCompactSpace S.Marked := lc_of_local S.local_pSub

def X (x) := vx (S.p x)
def Y (x) := vy (S.p x)

lemma X_mem (x) : S.X x ∈ S.V := S.real_V.vx_mem (S.p_mem _)
lemma Y_mem (x) : S.Y x ∈ S.V := S.real_V.vy_mem (S.p_mem _)

@[fun_prop] lemma continuous_X : Continuous S.X :=
  vx.continuous_of_finiteDimensional.comp S.continuous_p
@[fun_prop] lemma continuous_Y : Continuous S.Y :=
  vy.continuous_of_finiteDimensional.comp S.continuous_p
@[simp] lemma star_X (x) : star (S.X x) = S.X x := star_vx _
@[simp] lemma star_Y (x) : star (S.Y x) = S.Y x := star_vy _

@[simp] lemma X_add_Y (x) : S.X x + Complex.I • S.Y x = S.p x := vx_add_vy _

@[simp] lemma real_ρ (γ) : barM (S.ρ γ) = S.ρ γ := by
  ext j k : 1
  obtain ⟨n, h⟩ := S.int_ρ γ j k
  simp [h]

@[simp] lemma parts_ρ (γ u v) :
    S.ω.parts (S.ρ γ *ᵥ u) (S.ρ γ *ᵥ v) = S.ω.parts u v := by
  funext
  simp only [BlockPairing.parts_apply, (S.aligned_ρ _).atBlock_mulVec, S.bilin_ρ]

@[simp] lemma X_deck (γ : S.Γ) (x) : S.X (γ • x) = S.ρ γ *ᵥ S.X x := by
  rw [X, p_deck, vx_mv (S.real_ρ _), X]
@[simp] lemma Y_deck (γ : S.Γ) (x) : S.Y (γ • x) = S.ρ γ *ᵥ S.Y x := by
  rw [Y, p_deck, vy_mv (S.real_ρ _), Y]

lemma X_smul (g : G) (x) :
    S.X (g • x) = (g 0 0 : ℂ) • S.X x + (g 0 1 : ℂ) • S.Y x := by
  rw [X, p_smul, vx_rowAct, X, Y]
lemma Y_smul (g : G) (x) :
    S.Y (g • x) = (g 1 0 : ℂ) • S.X x + (g 1 1 : ℂ) • S.Y x := by
  rw [Y, p_smul, vy_rowAct, X, Y]

/-! ### Area, radius -/

def area (x : S.Marked) : I → ℝ := S.ω.areas (S.p x)

lemma area_pos (x i) : 0 < S.area x i := S.positive _ _

lemma ofReal_area (x i) : (S.area x i : ℂ) = S.ω.parts (S.X x) (S.Y x) i :=
  S.ω.ofReal_areas ..

@[fun_prop] lemma continuous_area : Continuous S.area :=
  S.ω.continuous_areas.comp S.continuous_p

@[simp] lemma area_deck (γ : S.Γ) (x) : S.area (γ • x) = S.area x := by
  funext i
  exact Complex.ofReal_injective (by simp [ofReal_area])

@[simp] lemma area_multi (g : I → G) (x) : S.area (g • x) = S.area x := by
  funext i
  simp [area, BlockPairing.areas, Blocks.atBlock_rows]

@[simp] lemma area_smul (g : G) (x) : S.area (g • x) = S.area x :=
  S.area_multi (fun _ => g) x

@[simp] lemma area_radial (r : I → Radius) (x i) :
    S.area (r • x) i = (r i : ℝ)^2 * S.area x i := by
  unfold area
  rw [p_radial, BlockPairing.areas_scale_real]

def radius (x : S.Marked) (i : I) : Radius :=
  ⟨Real.sqrt (S.area x i), Real.sqrt_pos.2 (S.area_pos _ _)⟩

@[simp] lemma sq_radius (x i) : (S.radius x i : ℝ)^2 = S.area x i :=
  Real.sq_sqrt (S.area_pos _ _).le

lemma radius_one_iff (x) : S.radius x = 1 ↔ S.area x = 1 := by
  constructor
  · intro h
    funext i
    rw [← sq_radius, h]; simp
  · intro h
    ext; simp [radius, h]

@[fun_prop] lemma continuous_radius : Continuous S.radius := by
  unfold radius; fun_prop

@[simp] lemma radius_deck (γ : S.Γ) (x) : S.radius (γ • x) = S.radius x := by
  ext; simp [radius]
@[simp] lemma radius_multi (g : I → G) (x) : S.radius (g • x) = S.radius x := by
  ext; simp [radius]
@[simp] lemma radius_smul (g : G) (x) : S.radius (g • x) = S.radius x := by
  ext; simp [radius]
@[simp] lemma radius_radial (r : I → Radius) (x) :
    S.radius (r • x) = r * S.radius x := by
  ext i; simp [radius, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (r i).2.le]

/-! ### Quotient -/

abbrev Cone := OrbitSpace S.Γ S.Marked

def π : S.Marked → S.Cone := OrbitSpace.mk _

lemma surjective_π : Surjective S.π := OrbitSpace.surjective_mk

lemma isOpenQuotientMap_π : IsOpenQuotientMap S.π := OrbitSpace.isOpenQuotientMap_mk
@[fun_prop] lemma continuous_π : Continuous S.π := OrbitSpace.continuous_mk
lemma isOpenMap_π : IsOpenMap S.π := OrbitSpace.isOpenMap_mk

lemma dist_π_le (x y) : dist (S.π x) (S.π y) ≤ dist x y := OrbitSpace.dist_mk_le ..
lemma dist_π_lt_iff {x z r} :
    dist (S.π x) z < r ↔ ∃ y, S.π y = z ∧ dist x y < r := OrbitSpace.dist_mk_lt_iff
lemma le_dist_π_iff {x z r} :
    r ≤ dist (S.π x) z ↔ ∀ y, S.π y = z → r ≤ dist x y := OrbitSpace.le_dist_mk_iff

lemma π_eq {x y} : S.π x = S.π y ↔ ∃ γ : S.Γ, γ • x = y := OrbitSpace.mk_eq_mk

@[simp] lemma π_deck (γ : S.Γ) (x) : S.π (γ • x) = S.π x := OrbitSpace.mk_smul ..
@[simp] lemma π_multi (g : I → G) (x) : S.π (g • x) = g • S.π x := rfl
@[simp] lemma π_smul (g : G) (x) : S.π (g • x) = g • S.π x := rfl
@[simp] lemma π_radial (r : I → Radius) (x) : S.π (r • x) = r • S.π x := rfl
@[simp] lemma π_scale (r : Radius) (x) : S.π (r • x) = r • S.π x := rfl

def radiusQ : S.Cone → I → Radius :=
  OrbitSpace.lift S.radius S.radius_deck

@[fun_prop] lemma continuous_radiusQ : Continuous S.radiusQ :=
  OrbitSpace.continuous_lift S.continuous_radius _

@[simp] lemma radiusQ_π (x) : S.radiusQ (S.π x) = S.radius x := rfl
@[simp] lemma radiusQ_multi (g : I → G) (x) : S.radiusQ (g • x) = S.radiusQ x := by
  obtain ⟨x,rfl⟩ := S.surjective_π x
  rw [← π_multi]; exact S.radius_multi ..
@[simp] lemma radiusQ_smul (g : G) (x) : S.radiusQ (g • x) = S.radiusQ x := by
  obtain ⟨x,rfl⟩ := S.surjective_π x
  rw [← π_smul]; exact S.radius_smul ..
@[simp] lemma radiusQ_radial (r : I → Radius) (x) :
    S.radiusQ (r • x) = r * S.radiusQ x := by
  obtain ⟨x,rfl⟩ := S.surjective_π x
  rw [← π_radial]; exact S.radius_radial ..

/-! ### Unit area -/

abbrev Marked1 := {x : S.Marked // S.radius x = 1}
abbrev Space := {x : S.Cone // S.radiusQ x = 1}

@[simp] lemma radius_marked1 (x : S.Marked1) : S.radius x = 1 := x.prop
@[simp] lemma area_marked1 (x : S.Marked1) : S.area x = 1 :=
  (S.radius_one_iff _).mp x.prop
@[simp] lemma radiusQ_space (x : S.Space) : S.radiusQ x = 1 := x.prop

def π1 (x : S.Marked1) : S.Space := ⟨S.π x, x.prop⟩

instance : LocallyCompactSpace S.Marked1 :=
  (isClosed_eq S.continuous_radius (continuous_const (y := 1))).locallyCompactSpace

instance : MulAction (I → G) S.Marked1 where
  smul g x := ⟨g • x.val, (S.radius_multi g x.val).trans x.prop⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

@[simp, norm_cast]
lemma marked1_multi_val (g : I → G) (x : S.Marked1) :
    ((g • x : S.Marked1) : S.Marked) = g • (x : S.Marked) := rfl

instance : ContinuousSMul (I → G) S.Marked1 where
  continuous_smul := (continuous_fst.smul continuous_snd.subtype_val).subtype_mk _

instance : MulAction G S.Marked1 where
  smul g x := ⟨g • x.val, (S.radius_smul g x.val).trans x.prop⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

@[simp, norm_cast]
lemma marked1_smul_val (g : G) (x : S.Marked1) :
    ((g • x : S.Marked1) : S.Marked) = g • (x : S.Marked) := rfl

instance : ContinuousSMul G S.Marked1 where
  continuous_smul := (continuous_fst.smul continuous_snd.subtype_val).subtype_mk _

instance : MulAction S.Γ S.Marked1 where
  smul g x := ⟨g • x.val, (S.radius_deck g x.val).trans x.prop⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

@[simp, norm_cast]
lemma marked1_deck_val (g : S.Γ) (x : S.Marked1) :
    ((g • x : S.Marked1) : S.Marked) = g • (x : S.Marked) := rfl

instance : LocallyCompactSpace S.Space :=
  (isClosed_eq S.continuous_radiusQ (continuous_const (y := 1))).locallyCompactSpace

instance : MulAction (I → G) S.Space where
  smul g x := ⟨g • x.val, (S.radiusQ_multi g x.val).trans x.prop⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

@[simp, norm_cast]
lemma space_multi_val (g : I → G) (x : S.Space) :
    ((g • x : S.Space) : S.Cone) = g • (x : S.Cone) := rfl

instance : ContinuousSMul (I → G) S.Space where
  continuous_smul := (continuous_fst.smul continuous_snd.subtype_val).subtype_mk _

instance : MulAction G S.Space where
  smul g x := ⟨g • x.val, (S.radiusQ_smul g x.val).trans x.prop⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

@[simp, norm_cast]
lemma space_smul_val (g : G) (x : S.Space) :
    ((g • x : S.Space) : S.Cone) = g • (x : S.Cone) := rfl

instance : ContinuousSMul G S.Space where
  continuous_smul := (continuous_fst.smul continuous_snd.subtype_val).subtype_mk _

instance : SMulCommClass S.Γ G S.Marked1 :=
  ⟨fun γ g x => Subtype.ext (smul_comm γ g x.val)⟩
instance : SMulCommClass S.Γ (I → G) S.Marked1 :=
  ⟨fun γ g x => Subtype.ext (smul_comm γ g x.val)⟩
instance : SMulCommClass G S.Γ S.Marked1 := .symm ..
instance : SMulCommClass (I → G) S.Γ S.Marked1 := .symm ..

instance : IsIsometricSMul S.Γ S.Marked1 where
  isometry_smul γ _ _ := isometry_smul S.Marked γ _ _

@[simp, norm_cast] lemma π1_val (x : S.Marked1) : (S.π1 x : S.Cone) = S.π x := rfl

@[simp] lemma π1_deck (γ : S.Γ) (x) : S.π1 (γ • x) = S.π1 x :=
  Subtype.ext (S.π_deck γ x)
@[simp] lemma π1_multi (g : I → G) (x) : S.π1 (g • x) = g • S.π1 x := rfl
@[simp] lemma π1_smul (g : G) (x) : S.π1 (g • x) = g • S.π1 x := rfl

lemma π1_eq {x y} : S.π1 x = S.π1 y ↔ ∃ γ : S.Γ, γ • x = y := by
  simp [Subtype.ext_iff, π_eq]

lemma surjective_π1 : Surjective S.π1 := by
  intro z
  obtain ⟨x, hx⟩ := S.surjective_π z.val
  exact ⟨⟨x, by rw [← radiusQ_π, hx, radiusQ_space]⟩, Subtype.ext hx⟩

lemma dist_π1_le (x y) : dist (S.π1 x) (S.π1 y) ≤ dist x y := S.dist_π_le x y

@[fun_prop] lemma continuous_π1 : Continuous S.π1 :=
  (S.continuous_π.comp continuous_subtype_val).subtype_mk _

lemma dist_π1_lt_iff {x z r} :
    dist (S.π1 x) z < r ↔ ∃ y, S.π1 y = z ∧ dist x y < r := by
  constructor
  · intro h
    obtain ⟨y,hy,hy'⟩ := (S.dist_π_lt_iff (x := x) (z := z)).mp h
    exact ⟨⟨y, by rw [← radiusQ_π, hy, radiusQ_space]⟩, Subtype.ext hy, hy'⟩
  · rintro ⟨y,rfl,h⟩
    exact (S.dist_π1_le x y).trans_lt h

lemma le_dist_π1_iff {x z r} :
    r ≤ dist (S.π1 x) z ↔ ∀ y, S.π1 y = z → r ≤ dist x y := by
  rw [← not_lt, dist_π1_lt_iff]
  simp

lemma isOpenMap_π1 : IsOpenMap S.π1 := by
  intro s hs
  refine Metric.isOpen_iff.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hs x hx
  refine ⟨r,hr,?_⟩
  intro z hz
  obtain ⟨y,rfl,hy⟩ := S.dist_π1_lt_iff.mp (Metric.mem_ball'.mp hz)
  exact ⟨y,hr' (Metric.mem_ball'.mpr hy),rfl⟩

lemma isOpenQuotientMap_π1 : IsOpenQuotientMap S.π1 :=
  ⟨S.surjective_π1,S.continuous_π1,S.isOpenMap_π1⟩

def unit (x : S.Marked) : S.Marked1 :=
  ⟨(S.radius x)⁻¹ • x, by simp⟩

lemma unit_val (x) : (S.unit x : S.Marked) = (S.radius x)⁻¹ • x := rfl

@[fun_prop]
lemma continuous_unit : Continuous S.unit := by unfold unit; fun_prop

@[simp]
lemma radius_unit (x) : S.radius x • (S.unit x : S.Marked) = x := smul_inv_smul ..

@[simp]
lemma unit_marked1 (x : S.Marked1) : S.unit x = x := by
  apply Subtype.ext
  simp [unit_val]

lemma surjective_unit : Surjective S.unit :=
  fun x => ⟨_,S.unit_marked1 x⟩

@[simp] lemma unit_radial (r : I → Radius) (x) : S.unit (r • x) = S.unit x := by
  apply Subtype.ext
  simp [unit_val,mul_smul]

@[simp] lemma unit_smul (g : G) (x) : S.unit (g • x) = g • S.unit x := by
  apply Subtype.ext
  simp [unit_val]
  exact smul_comm ..

@[simp] lemma unit_multi (g : I → G) (x) : S.unit (g • x) = g • S.unit x := by
  apply Subtype.ext
  simp [unit_val]
  exact smul_comm ..

@[simp] lemma unit_deck (g : S.Γ) (x) : S.unit (g • x) = g • S.unit x := by
  apply Subtype.ext
  simp [unit_val]
  exact smul_comm ..

def unitQ (x : S.Cone) : S.Space :=
  ⟨(S.radiusQ x)⁻¹ • x, by simp⟩

lemma unitQ_val (x) : (S.unitQ x : S.Cone) = (S.radiusQ x)⁻¹ • x := rfl

@[fun_prop]
lemma continuous_unitQ : Continuous S.unitQ := by unfold unitQ; fun_prop

@[simp]
lemma radiusQ_unitQ (x) : S.radiusQ x • (S.unitQ x : S.Cone) = x := smul_inv_smul ..

@[simp]
lemma unitQ_space (x : S.Space) : S.unitQ x = x := by
  apply Subtype.ext
  simp [unitQ_val]

lemma surjective_unitQ : Surjective S.unitQ :=
  fun x => ⟨_,S.unitQ_space x⟩

@[simp] lemma unitQ_radial (r : I → Radius) (x) : S.unitQ (r • x) = S.unitQ x := by
  apply Subtype.ext
  simp [unitQ_val]
  rw [mul_smul (S.radiusQ x)⁻¹ r⁻¹ (r • x), inv_smul_smul]

@[simp] lemma unitQ_smul (g : G) (x) : S.unitQ (g • x) = g • S.unitQ x := by
  apply Subtype.ext
  simp [unitQ_val]
  exact smul_comm ..

@[simp] lemma unitQ_multi (g : I → G) (x) : S.unitQ (g • x) = g • S.unitQ x := by
  apply Subtype.ext
  simp [unitQ_val]
  exact smul_comm ..

@[simp]
lemma π1_unit (x) : S.π1 (S.unit x) = S.unitQ (S.π x) := rfl

lemma distortion_cone (g : G) (x y : S.Cone) :
    dist (g • x) (g • y) ≤ stretch g ^ 2 * dist x y := by
  apply (div_le_iff₀' (pow_pos (stretch_pos g) 2)).mp
  rw [OrbitSpace.le_dist_iff]
  rintro a rfl b rfl
  exact (div_le_iff₀' (pow_pos (stretch_pos g) 2)).mpr
    ((S.dist_π_le (g • a) (g • b)).trans (S.distortion g a b))

lemma distortion_space (g : G) (x y : S.Space) :
    dist (g • x) (g • y) ≤ stretch g ^ 2 * dist x y := S.distortion_cone g x y

lemma displacement_cone : ∃ C : ℝ, 0 < C ∧ ∀ (g : G) (x : S.Cone),
    dist (g • x) x ≤ C * dist g 1 := by
  obtain ⟨C,Cpos,hC⟩ := S.displacement
  refine ⟨C,Cpos,?_⟩
  intro g x
  obtain ⟨x,rfl⟩ := S.surjective_π x
  exact (S.dist_π_le (g • x) x).trans (hC g x)

lemma displacement_space : ∃ C : ℝ, 0 < C ∧ ∀ (g : G) (x : S.Space),
    dist (g • x) x ≤ C * dist g 1 := by
  obtain ⟨C,Cpos,hC⟩ := S.displacement_cone
  exact ⟨C,Cpos,fun g x => hC g x⟩

end Scene
end OAI.NumberTheory.Transcendence.Arcs
