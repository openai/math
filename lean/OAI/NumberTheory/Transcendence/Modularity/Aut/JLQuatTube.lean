module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLQuatMatch
import OAI.NumberTheory.Transcendence.Modularity.Aut.JLQuatQA
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow


noncomputable section

open Filter Topology
open scoped Quaternion

namespace OAI.NumberTheory.Transcendence.Modularity.JL.Match

open CH (disc matrix M2)

variable {q : Nat.Primes}

local notation "F" => ℚ_[q]
local notation "D" => Dq.Alg q
local notation "M" => M2 F

/-- A linear identification respecting multiplication by d. -/
structure Frame (d : Dq q) where
  g : GLq q
  cp : (matrix F).cp g.val = (Dq.ch q).cp d.val
  regular : ¬ IsSquare (disc ((Dq.ch q).cp d.val))
  L : D ≃ₗ[F] M
  one : L 1 = 1
  left (x) : L (d.val * x) = g.val * L x
  right (x) : L (x * d.val) = L x * g.val

namespace Frame

section

open QuaternionAlgebra

variable {K : Type*} [Field K] {a b : K}

private def copy : ℍ[K,a,b] ≃ₗ[K] ℍ[K,a,1] where
  toFun x := ⟨x.re,x.imI,x.imJ,x.imK⟩
  invFun x := ⟨x.re,x.imI,x.imJ,x.imK⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem copy_spec {x : ℍ[K,a,b]} (hj : x.imJ = 0) (hk : x.imK = 0) :
    (QA.ch ..).cp (copy x) = (QA.ch ..).cp x ∧
    (∀ y, copy (x * y) = copy x * copy y) ∧
    ∀ y, copy (y * x) = copy y * copy x := by
  refine ⟨Prod.ext rfl ?_, fun y => ?_, fun y => ?_⟩
  · change QA.nrd _ = QA.nrd _
    simp [QA.nrd_def, copy, hj, hk]
  · ext <;> simp [copy,hj,hk]
  · ext <;> simp [copy,hj,hk]

end

variable {d : Dq q}

private theorem make (hd : ¬ IsSquare (disc ((Dq.ch q).cp d.val)))
    {a b : F} (ha : a ≠ 0)
    (e : ℍ[F,a,b] ≃ₐ[F] D) (he : e (QA.i ..) = (Dq.ch q).delta d.val) :
    Nonempty (Frame d) := by
  have h : QA.i a b =
      (-(Dq.ch q).tr d.val) • 1 + (2 : F) • e.symm d.val := by
    apply e.injective
    rw [he, CH.delta, map_add, map_smul, map_one, map_smul, e.apply_symm_apply]
  have hj : (e.symm d.val).imJ = 0 := by
    simpa [QA.i] using congrArg QuaternionAlgebra.imJ h.symm
  have hk : (e.symm d.val).imK = 0 := by
    simpa [QA.i] using congrArg QuaternionAlgebra.imK h.symm
  obtain ⟨hcp,hl,hr⟩ := copy_spec hj hk
  obtain ⟨f⟩ := (QA.split_matrix_iff ha one_ne_zero).mp QA.Split.one
  let L := e.symm.toLinearEquiv.trans (copy.trans f.toLinearEquiv)
  have heq : (matrix F).cp (L d.val) = (Dq.ch q).cp d.val :=
    ((QA.ch ..).cp_equiv (matrix F) f _).trans
      (hcp.trans ((Dq.ch q).cp_equiv (QA.ch ..) e.symm d.val))
  have hu : IsUnit (L d.val) := by
    rw [(matrix F).isUnit_iff]
    change IsUnit ((matrix F).cp _).2
    rw [heq]
    exact d.isUnit.map (Dq.ch q).det
  refine ⟨⟨hu.unit, heq, hd, L, ?_, fun x => ?_, fun x => ?_⟩⟩
  · change f (copy (e.symm 1)) = _
    rw [map_one]; exact map_one f
  · change f (copy (e.symm _)) = _
    rw [map_mul, hl, map_mul]
    rfl
  · change f (copy (e.symm _)) = _
    rw [map_mul, hr, map_mul]
    rfl

theorem nonempty (hd : d ∉ Subgroup.center (Dq q)) : Nonempty (Frame d) := by
  have h := Dq.disc_nonsquare q hd
  obtain ⟨_,hy⟩ := (Dq.ch q).noncommuting (QA.nonsquare_ne h) (Dq.noncomm q)
  obtain ⟨ha,_,_,e,he⟩ := QA.presentation (Dq.ch q) (Dq.aniso q) hy
  exact make h ha e he

variable (f : Frame d)

include f in
theorem disc_ne : disc ((Dq.ch q).cp d.val) ≠ 0 := QA.nonsquare_ne f.regular

theorem at_d : f.L d.val = f.g.val := by simpa [f.one] using f.left 1

theorem continuous : Continuous f.L :=
  IsModuleTopology.continuous_of_linearMap f.L.toLinearMap

theorem continuous_symm : Continuous f.L.symm := by
  have : IsModuleTopology F M :=
    inferInstanceAs (IsModuleTopology F (Fin 2 → Fin 2 → F))
  exact IsModuleTopology.continuous_of_linearMap f.L.symm.toLinearMap

theorem left_commute {z : D} (hz : Commute d.val z) (x : D) :
    f.L (z * x) = f.L z * f.L x := by
  obtain ⟨a,b,rfl⟩ := ((Dq.ch q).commute_iff' f.disc_ne).mp hz
  simp only [add_mul, smul_mul_assoc, one_mul, map_add, map_smul, f.one, f.left, f.at_d]

/-! ## Good cone -/

/-- Left multiplication still scales the norm. -/
def Good (x : D) : Prop :=
  ∀ z, ‖QA.nrd (f.L.symm (f.L x * f.L z))‖ = ‖QA.nrd (x * z)‖

theorem good_of_commute {x : D} (hx : Commute d.val x) : f.Good x :=
  fun z => by rw [← f.left_commute hx, LinearEquiv.symm_apply_apply]

theorem Good.isUnit {f : Frame d} {x : D} (h : f.Good x) (hx : x ≠ 0) :
    IsUnit (f.L x) := by
  have hi : Function.Injective (LinearMap.mulLeft F (f.L x)) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨z,rfl⟩ := f.L.surjective y
    change f.L x * f.L z = 0 at hy
    have hz : z = 0 := by
      apply (Dq.nrd_eq_zero q z).mp
      have := (h z).symm
      rw [hy, map_zero, map_zero, norm_zero, norm_eq_zero, map_mul, mul_eq_zero] at this
      exact this.resolve_left (mt (Dq.nrd_eq_zero q x).mp hx)
    rw [hz, map_zero]
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp hi 1
  exact IsUnit.of_mul_eq_one y hy

/-- Uniformization of neighborhoods, using homogeneity in the D argument. -/
private theorem homogeneous {X : Type*} [TopologicalSpace X]
    {p : X → D → Prop} {x : X}
    (hloc : ∀ z : D, z ≠ 0 → ∀ᶠ t : X × D in 𝓝 (x,z), p t.1 t.2)
    (hsmul : ∀ y z (a : F), a ≠ 0 → p y (a • z) → p y z)
    (hzero : ∀ y, p y 0) :
    ∀ᶠ y in 𝓝 x, ∀ z, p y z := by
  obtain ⟨c,hc⟩ := NormedField.exists_one_lt_norm F
  have hc' : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hc)
  let e : D ≃ₗ[F] (Fin 4 → F) := QuaternionAlgebra.linearEquivTuple ..
  let S := e ⁻¹' (Metric.closedBall 0 1 \ Metric.ball 0 (1 / ‖c‖))
  have hS : IsCompact S := (QA.tupleHomeo ..).isCompact_preimage.mpr
    ((isCompact_closedBall ..).diff Metric.isOpen_ball)
  have h0 : (0 : D) ∉ S := by simp [S, hc']
  have h := hS.eventually_forall_of_forall_eventually
    (P := p) (fun z hz => hloc z (by rintro rfl; exact h0 hz))
  filter_upwards [h] with y hy z
  by_cases hz : z = 0
  · exact hz.symm ▸ hzero y
  obtain ⟨a,ha,hu,hl,_⟩ := rescale_to_shell hc zero_lt_one ((e.map_ne_zero_iff).mpr hz)
  apply hsmul y z a ha
  apply hy
  simpa [S] using And.intro hu.le hl

private theorem norm_cancel {a : F} (ha : a ≠ 0) {x y : D}
    (h : ‖QA.nrd (a • x)‖ = ‖QA.nrd (a • y)‖) : ‖QA.nrd x‖ = ‖QA.nrd y‖ := by
  simpa [QA.nrd_smul, ha] using h

private theorem norm_local {X : Type*} [TopologicalSpace X]
    {r : ℝ} (hr : r ≠ 0) {f : X → F} (hf : Continuous f) {x : X} (h : ‖f x‖ = r) :
    ∀ᶠ y in 𝓝 x, ‖f y‖ = r := by
  have ho : IsOpen {y | ‖f y‖ = r} := by
    simpa [Set.preimage, mem_sphere_zero_iff_norm] using
      (IsUltrametricDist.isOpen_sphere 0 hr).preimage hf
  exact ho.mem_nhds h

theorem good_loc {x : D} (hx : x ≠ 0) (h : f.Good x) : ∀ᶠ y in 𝓝 x, f.Good y := by
  unfold Good
  refine homogeneous ?_ ?_ (by simp)
  · intro z hz
    have hr : ‖QA.nrd (x * z)‖ ≠ 0 := by simp [Dq.nrd_eq_zero, hx, hz]
    filter_upwards [norm_local hr
      (QA.continuous_nrd.comp (f.continuous_symm.comp
        ((f.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd))))
        (x := (x,z)) (h z),
      norm_local hr (QA.continuous_nrd.comp (continuous_fst.mul continuous_snd)) (x := (x,z)) rfl]
      with t ht ht'
    exact ht.trans ht'.symm
  · intro y z a ha
    rw [map_smul, mul_smul_comm, mul_smul_comm, map_smul]
    exact norm_cancel ha

/-- Simultaneous tube: any intertwiner on either side, between
any nearby elements, is good. -/
theorem tube : ∃ S ∈ 𝓝 d.val, ∀ u ∈ S, ∀ v ∈ S, ∀ x : D,
    u * x = x * v ∨ f.L u * f.L x = f.L x * f.L v → f.Good x := by
  let rel (w : D × D) (x : D) :=
    w.1 * x = x * w.2 ∨ f.L w.1 * f.L x = f.L x * f.L w.2
  have hc : IsClosed {t : (D × D) × D | rel t.1 t.2} :=
    (isClosed_eq (continuous_fst.fst.mul continuous_snd)
      (continuous_snd.mul continuous_fst.snd)).union
      (isClosed_eq
        ((f.continuous.comp continuous_fst.fst).mul (f.continuous.comp continuous_snd))
        ((f.continuous.comp continuous_snd).mul (f.continuous.comp continuous_fst.snd)))
  let w := (d.val,d.val)
  suffices h : ∀ᶠ w' in 𝓝 w, ∀ x, rel w' x → f.Good x by
    rw [nhds_prod_eq] at h
    obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp h
    exact ⟨_, inter_mem hU hV, fun u hu v hv => @h (u,v) ⟨hu.1,hv.2⟩⟩
  refine homogeneous ?_ ?_ (fun _ _ => f.good_of_commute (Commute.zero_right _))
  · intro z hz
    by_cases hw : rel w z
    · have hg : f.Good z := by
        apply f.good_of_commute
        rcases hw with h|h
        · exact h
        · change f.L d.val * _ = _ * f.L d.val at h
          exact f.L.injective (by rw [f.left, f.right, ← f.at_d, h])
      filter_upwards [continuous_snd.continuousAt.eventually (f.good_loc hz hg)] with t ht
      exact fun _ => ht
    · filter_upwards [hc.isOpen_compl.mem_nhds (x := (w,z)) hw] with t ht
      exact fun he => (ht he).elim
  · intro y z a ha h hr t
    have := h (by
      rcases hr with hr|hr
      · left; rw [mul_smul_comm, smul_mul_assoc, hr]
      · right; rw [map_smul, mul_smul_comm, smul_mul_assoc, hr]) t
    rw [map_smul, smul_mul_assoc, map_smul, smul_mul_assoc] at this
    exact norm_cancel ha this

/-! ## Unit group correspondence -/

theorem unit_L (x : GLq q) : IsUnit (f.L.symm x.val) :=
  (Dq.isUnit_iff q _).mpr ((f.L.symm.map_ne_zero_iff).mpr x.ne_zero)

/-- Matrix units embed in division units, not multiplicatively. -/
def inj (x : GLq q) : Dq q := (unit_L f x).unit

theorem inj_val (x : GLq q) : (f.inj x).val = f.L.symm x.val := rfl
theorem L_inj (x : GLq q) : f.L (f.inj x).val = x.val := f.L.apply_symm_apply _

theorem openEmbedding_inj : IsOpenEmbedding f.inj := by
  let e : D ≃ₜ M :=
    { f.L with
      continuous_toFun := f.continuous
      continuous_invFun := f.continuous_symm }
  exact IsOpenEmbedding.of_comp _ QA.openEmbedding_val
    (e.symm.isOpenEmbedding.comp (GLq.val_openEmbedding q))

theorem inj_one : f.inj 1 = 1 :=
  Units.ext (f.L.injective (by rw [L_inj, Units.val_one, Units.val_one, f.one]))

theorem inj_g : f.inj f.g = d :=
  Units.ext (f.L.injective (by rw [L_inj, f.at_d]))

theorem inj_left (x) : f.inj (f.g * x) = d * f.inj x :=
  Units.ext (f.L.injective (by rw [L_inj, Units.val_mul, Units.val_mul, f.left, L_inj]))

theorem inj_right (x) : f.inj (x * f.g) = f.inj x * d :=
  Units.ext (f.L.injective (by rw [L_inj, Units.val_mul, Units.val_mul, f.right, L_inj]))

theorem inj_right_inv (x) : f.inj (x * f.g⁻¹) = f.inj x * d⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← inj_right, inv_mul_cancel_right]

theorem exists_inj {y : Dq q} (hy : f.Good y.val) : ∃ x, f.inj x = y :=
  ⟨(hy.isUnit y.ne_zero).unit, Units.ext (f.L.symm_apply_apply _)⟩

/-- Right cosets at good x transport. -/
theorem coset {x : GLq q} (h : f.Good (f.inj x).val) (n : ℕ) (y : GLq q) :
    f.inj (x⁻¹ * y) ∈ Dq.filtration q n ↔ (f.inj x)⁻¹ * f.inj y ∈ Dq.filtration q n := by
  have norm (z w : D) (he : x.val * f.L z = f.L ((f.inj x).val * w)) :
      ‖QA.nrd z‖ = ‖QA.nrd w‖ := by
    have hh := (h z).symm
    rw [L_inj, he, LinearEquiv.symm_apply_apply, map_mul, map_mul, norm_mul, norm_mul] at hh
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr ((f.inj x).isUnit.map QA.nrd).ne_zero) hh
  have he : x.val * f.L (f.inj (x⁻¹ * y)).val =
      f.L ((f.inj x).val * ((f.inj x)⁻¹ * f.inj y).val) := by
    rw [L_inj, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel_left, mul_inv_cancel_left, L_inj]
  have hu (z : Dq q) : z ∈ Dq.U q ↔ ‖QA.nrd z.val‖ = 1 := Dq.mem_U_iff_norm q
  rw [Dq.mem_filtration, Dq.mem_filtration, hu, hu, norm _ _ he]
  rw [norm (_ - _) (((f.inj x)⁻¹ * f.inj y).val - 1) (by
    rw [map_sub, mul_sub, mul_sub, map_sub, he, mul_one, L_inj, f.one, mul_one])]

theorem inj_left_commute {z : GLq q} (hz : Commute d (f.inj z)) (x) :
    f.inj (z * x) = f.inj z * f.inj x := by
  have hv : Commute d.val (f.inj z).val := congrArg Units.val hz.eq
  exact Units.ext (f.L.injective (by
    rw [L_inj, Units.val_mul, Units.val_mul, f.left_commute hv, L_inj, L_inj]))

local notation "cpD" => CH.cp (Dq.ch q)
local notation "cpM" => CH.cp (matrix F)

/-! ## Nearby representatives -/

/-- The pair admits a common regular representative in the centralizer, in S. -/
def Nearby (S : Set D) (p : F × F) : Prop :=
  ¬ IsSquare (disc p) ∧
  ∃ z : GLq q, (f.inj z).val ∈ S ∧ Commute d (f.inj z) ∧
    cpD (f.inj z).val = p ∧ cpM z.val = p

/-- This holds on a neighborhood of the given pair: solve for a+b*d,
using that the discriminant scales by b squared. -/
theorem nearby {S : Set D} (h : S ∈ 𝓝 d.val) :
    ∀ᶠ p in 𝓝 (cpD d.val), f.Nearby S p := by
  let r := cpD d.val
  let a (z : (F × F) × F) := (z.1.1 - z.2 * r.1) / 2
  let u (z : (F × F) × F) := a z • (1 : D) + z.2 • d.val
  have hu : Tendsto u (𝓝 (r,1)) (𝓝 d.val) :=
    (show Continuous u by unfold u a; fun_prop).tendsto' _ _ (by simp [u,a])
  have hw := hu.eventually (show ∀ᶠ x in 𝓝 d.val, x ∈ S from h)
  rw [nhds_prod_eq] at hw
  obtain ⟨P,hP,B,hB,hw⟩ := mem_prod_iff.mp hw

  have hb2 : (fun b : F => b ^ 2) '' B ∈ 𝓝 (1 : F) := by
    convert image_mem_map (m := fun b : F => b ^ 2) hB
    rw [(hasStrictDerivAt_pow 2 (1:F)).map_nhds_eq (by norm_num), one_pow]
  have hr : disc r ≠ 0 := f.disc_ne
  have hd : Continuous (disc : F × F → F) := by unfold CH.disc; fun_prop
  have ht : Tendsto (fun p => disc p / disc r) (𝓝 r) (𝓝 1) :=
    (hd.div_const _).tendsto' _ _ (div_self hr)
  have hr2 : r.2 ≠ 0 := (d.isUnit.map (Dq.ch q).det).ne_zero
  filter_upwards [hP, ht.eventually_mem hb2, hd.continuousAt.eventually_ne hr,
    continuous_snd.continuousAt.eventually_ne hr2] with p hp hex hdp hp2
  obtain ⟨b,hb,he⟩ := hex
  change b ^ 2 = _ at he
  constructor
  · intro hs
    have := hs.div (he ▸ IsSquare.sq b)
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hdp] at this
    exact f.regular this
  have ha : CH.aff (a (p,b)) b r = p := by
    apply CH.disc_injective
    · dsimp [CH.aff, a]; ring
    · rw [CH.disc_aff, he, div_mul_cancel₀ _ hr]
  have hm : cpM (f.L (u (p,b))) = p := by
    dsimp only [u]
    rw [map_add, map_smul, map_smul, f.one, f.at_d, CH.cp_aff, f.cp]
    exact ha
  have hv : IsUnit (f.L (u (p,b))) := by
    rw [(matrix F).isUnit_iff, isUnit_iff_ne_zero]
    change (cpM _).2 ≠ 0
    rwa [hm]
  have hz : (f.inj hv.unit).val = u (p,b) := f.L.symm_apply_apply _
  have hc : Commute d.val (u (p,b)) :=
    ((Commute.one_right _).smul_right _).add_right ((Commute.refl _).smul_right _)
  exact ⟨hv.unit, hz.symm ▸ hw (show (p,b) ∈ P ×ˢ B from ⟨hp,hb⟩),
    Units.ext (by rw [Units.val_mul, Units.val_mul, hz]; exact hc),
    by rw [hz]; exact ((Dq.ch q).cp_aff ..).trans ha,
    hm⟩

/-! ## Slot transport -/

private theorem slot_iff {G : Type*} [Group G] (γ g : G) (K : Subgroup G)
    (h : g ∈ Subgroup.normalizer (K : Set G)) (x : G) :
    InSlot γ g K x ↔ x⁻¹ * (γ * x * g⁻¹) ∈ K := by
  unfold InSlot
  rw [Subgroup.mem_normalizer_iff.mp h, mul_inv_cancel_left]
  simp only [mul_assoc]

private theorem slot_conj {G : Type*} [Group G] (γ g : G) (K : Subgroup G)
    (c x : G) :
    InSlot (c⁻¹ * γ * c) g K x ↔ InSlot γ g K (c * x) := by
  simp only [InSlot, mul_inv_rev, mul_assoc]

private theorem affine_conj {A : Type*} [Ring A] [Algebra F A]
    (c γ : Aˣ) (a b : F) (t : Aˣ)
    (h : t.val = a • 1 + b • (c⁻¹ * γ * c).val) :
    (c * t * c⁻¹).val = a • 1 + b • γ.val := by
  rw [Units.val_mul, Units.val_mul, h, mul_add, mul_smul_comm, mul_smul_comm,
    mul_one, add_mul, smul_mul_assoc, smul_mul_assoc, Units.mul_inv,
    ← Units.val_mul, ← Units.val_mul, ← mul_assoc, mul_inv_cancel_left,
    mul_inv_cancel_right]

private theorem linked_conj {g γ : GLq q} {δ : Dq q} {K : Subgroup (GLq q)}
    {H : Subgroup (Dq q)} (h : LinkedSlots γ g K δ d H) (c e) :
    LinkedSlots (c⁻¹ * γ * c) g K (e⁻¹ * δ * e) d H := by
  obtain ⟨r,hx,hy,hr⟩ := h
  refine ⟨fun x y => r (c * x) (e * y), fun x => ?_, fun y => ?_, ?_⟩
  · rw [slot_conj, hx]
    exact (Equiv.mulLeft e).surjective.exists
  · rw [slot_conj, hy]
    exact (Equiv.mulLeft c).surjective.exists
  intro x y x' y' h h' a b t u ht hu
  have := hr _ _ _ _ h h' a b _ _ (affine_conj _ _ _ _ _ ht) (affine_conj _ _ _ _ _ hu)
  simpa [mul_assoc] using this

/-- Choose a tube S and levels so both cosets are inside and admit
nearby central representatives. -/
structure Levels (S : Set D) (n : ℕ) (K : Subgroup (GLq q)) : Prop where
  tube : ∀ u ∈ S, ∀ v ∈ S, ∀ x : D,
    u * x = x * v ∨ f.L u * f.L x = f.L x * f.L v → f.Good x
  mem_K (x) : x ∈ K ↔ f.inj x ∈ Dq.filtration q n
  bound_K (x) : x ∈ K → (f.inj (f.g*x)).val ∈ S ∧ f.Nearby S (cpM (f.g*x).val)
  bound_H (x) : x ∈ Dq.filtration q n → (d*x).val ∈ S ∧ f.Nearby S (cpD (d*x).val)

namespace Levels

variable {f}
variable {S : Set (Dq.Alg q)} {n : ℕ} {K : Subgroup (GLq q)}
  (l : Levels f S n K)

private theorem normal (d : Dq q) (n : ℕ) :
    d ∈ Subgroup.normalizer (Dq.filtration q n : Set (Dq q)) := by
  rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance]; trivial

include l

theorem normal_K : f.g ∈ Subgroup.normalizer (K : Set (GLq q)) := by
  refine Subgroup.mem_normalizer_iff.mpr fun x => ?_
  rw [l.mem_K, l.mem_K, f.inj_right_inv, f.inj_left]
  exact Subgroup.mem_normalizer_iff.mp (normal d n) _

theorem linked_near {z : GLq q} (hz : (f.inj z).val ∈ S) (hc : Commute d (f.inj z)) :
    LinkedSlots z f.g K (f.inj z) d (Dq.filtration q n) := by
  -- Identify good slots using inj.
  have transfer (x : GLq q) (hx : f.Good (f.inj x).val) :
      InSlot z f.g K x ↔ InSlot (f.inj z) d (Dq.filtration q n) (f.inj x) := by
    rw [slot_iff _ _ _ l.normal_K, l.mem_K, f.coset hx, f.inj_right_inv,
      f.inj_left_commute hc, slot_iff _ _ _ (normal d n)]
  refine ⟨fun x y => InSlot z f.g K x ∧ f.inj x = y ∧ f.Good y.val, ?_, ?_, ?_⟩
  · intro x
    refine ⟨fun hx => ⟨_, hx, rfl, ?_⟩, by rintro ⟨_,hx,_⟩; exact hx⟩
    refine l.tube _ hz _ (l.bound_K _ hx).1 _ (Or.inr ?_)
    rw [L_inj, L_inj, L_inj, mul_inv_cancel_left, ← Units.val_mul, ← Units.val_mul,
      ← mul_assoc, mul_inv_cancel_left]
  · intro y
    constructor
    · intro hy
      have hg : f.Good y.val := by
        refine l.tube _ hz _ (l.bound_H _ hy).1 _ (Or.inl ?_)
        rw [mul_inv_cancel_left, ← Units.val_mul, ← Units.val_mul, ← mul_assoc, mul_inv_cancel_left]
      obtain ⟨x,rfl⟩ := f.exists_inj hg
      exact ⟨x, (transfer x hg).mpr hy, rfl, hg⟩
    · rintro ⟨x,hx,rfl,hg⟩
      exact (transfer x hg).mp hx
  · rintro x y x' y' ⟨_,rfl,hg⟩ ⟨_,rfl,_⟩ a b t u ht hu
    have hcu : Commute d.val u.val := by
      rw [hu]
      have hc' : Commute d.val (f.inj z).val := congrArg Units.val hc.eq
      exact ((Commute.one_right _).smul_right _).add_right (hc'.smul_right _)
    have he : f.inj (t * x') = u * f.inj x' := by
      refine Units.ext (f.L.injective ?_)
      rw [L_inj, Units.val_mul, Units.val_mul, f.left_commute hcu, ht, hu,
        map_add, map_smul, map_smul, f.one, L_inj, L_inj]
    rw [mul_assoc, l.mem_K, f.coset hg, he, mul_assoc]

theorem linked (γ : GLq q) (δ : Dq q) (he : cpM γ.val = cpD δ.val) :
    LinkedSlots γ f.g K δ d (Dq.filtration q n) := by
  by_cases hp : f.Nearby S (cpD δ.val)
  · obtain ⟨hreg,z,hz,hc,hzd,hzm⟩ := hp
    have hd := QA.nonsquare_ne hreg
    obtain ⟨e,he'⟩ := Dq.conjugacy q (f.inj z) δ (by rwa [hzd]) hzd
    obtain ⟨c,hce⟩ := CH.matrix_conjugacy F z γ (by rwa [hzm]) (hzm.trans he.symm)
    rw [← hce, ← he']
    exact linked_conj (l.linked_near hz hc) c e
  refine ⟨fun _ _ => False, fun x => ?_, fun y => ?_, by simp⟩
  · simp only [exists_const_iff, and_false, iff_false]
    intro hx
    have := (l.bound_K _ hx).2
    rw [mul_inv_cancel_left, CH.cp_conj', he] at this
    exact hp this
  · simp only [exists_const_iff, and_false, iff_false]
    intro hy
    have := (l.bound_H _ hy).2
    rw [mul_inv_cancel_left, CH.cp_conj'] at this
    exact hp this

theorem matches_of_le (hK : K ≤ GLq.K q) :
    Match f.g K d (Dq.filtration q n) where
  le_K := hK
  co_H := Dq.co_filtration ..
  normal_K := l.normal_K
  normal_H := normal d n
  regular_K _ hx := (l.bound_K _ hx).2.1
  regular_H _ hx := (l.bound_H _ hx).2.1
  det := Units.ext (congrArg Prod.snd f.cp)
  slots γ δ ht hd := l.linked γ δ (Prod.ext ht hd)
  elliptic x hx y hy := by
    apply (l.bound_K _ hx).2.1
    rw [← (matrix F).cp_conj y]
    exact CH.disc_square_of_triangular _ ((G2.mem_B ..).mp hy)
  co_K := by
    apply (GLq.co_K q).of_le _ hK
    have he : (K : Set (GLq q)) = f.inj ⁻¹' Dq.filtration q n := Set.ext l.mem_K
    rw [he]
    exact (Dq.filtration_open q n).preimage f.openEmbedding_inj.continuous

end Levels

theorem shrink (K₀ : Subgroup (GLq q)) (hK₀ : K₀.IsCO) (n₀ : ℕ) :
    ∃ n ≥ n₀, ∃ K, K ≤ K₀ ∧ Match f.g K d (Dq.filtration q n) := by
  obtain ⟨S,hS,hTube⟩ := f.tube
  have hn := f.nearby hS
  have hc := Units.continuous_val.comp f.openEmbedding_inj.continuous
  have hvalD : Continuous (Units.val : Dq q → D) := Units.continuous_val
  have hcpD : Continuous cpD := QA.continuous_trd.prodMk QA.continuous_nrd
  have hcpM : Continuous cpM := by
    change Continuous (fun x : Matrix (Fin 2) (Fin 2) F => (x.trace,x.det))
    exact continuous_id.matrix_trace.prodMk continuous_id.matrix_det
  have mul {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] (x : G) :
      Tendsto (x * ·) (𝓝 1) (𝓝 x) :=
    (continuous_const.mul continuous_id).tendsto' _ _ (mul_one x)
  have hg : ∀ᶠ x in 𝓝 (1 : GLq q),
      (x ∈ K₀ ∧ x ∈ GLq.K q ∧ f.Good (f.inj x).val) ∧
      ((f.inj (f.g*x)).val ∈ S ∧ f.Nearby S (cpM (f.g*x).val)) := by
    refine (eventually_mem_set.mpr hK₀.nhds |>.and ((eventually_mem_set.mpr
      (GLq.co_K q).nhds).and ?_)).and ?_
    · exact (hc.tendsto' _ 1 (by simp [f.inj_one])).eventually
        (f.good_loc one_ne_zero (f.good_of_commute (Commute.one_right _)))
    · exact (((hc.tendsto' _ _ (congrArg Units.val f.inj_g)).comp (mul f.g)).eventually_mem hS).and
        (((hcpM.comp Units.continuous_val).tendsto' _ _ f.cp).comp (mul f.g) |>.eventually hn)
  have hd : ∀ᶠ x in 𝓝 (1 : Dq q),
      (d*x).val ∈ S ∧ f.Nearby S (cpD (d*x).val) := by
    have hv := (hvalD.tendsto d).comp (mul d)
    exact (hv.eventually_mem hS).and (((hcpD.tendsto _).comp hv).eventually hn)
  rw [f.openEmbedding_inj.isInducing.nhds_eq_comap, f.inj_one] at hg
  obtain ⟨U,hU,hg⟩ := hg
  obtain ⟨m,hm⟩ := Dq.filtration_basis q (inter_mem hU hd)

  -- Take as K the inj-preimage of the chosen level. It consists of good
  -- elements (in the sense that their images are good). Therefore coset
  -- compatibility applies; this already implies K is a subgroup.
  let n := max n₀ m
  let B : Set (GLq q) := f.inj ⁻¹' Dq.filtration q n
  replace hm := Set.Subset.trans
    (show (Dq.filtration q n : Set _) ⊆ _ from Dq.filtration_antitone q (le_max_right n₀ m)) hm
  replace hg := Set.Subset.trans
    (show B ⊆ f.inj ⁻¹' U from fun _ hx => (hm hx).1) hg
  have hb1 : 1 ∈ B := by simp [B,f.inj_one]
  have hb {x} (hx : x ∈ B) (y) : x⁻¹ * y ∈ B ↔ y ∈ B := by
    change f.inj (x⁻¹ * y) ∈ Dq.filtration q n ↔ f.inj y ∈ Dq.filtration q n
    rw [f.coset (hg hx).1.2.2]
    exact (Dq.filtration q n).mul_mem_cancel_left (inv_mem hx)
  let K : Subgroup (GLq q) :=
    { carrier := B
      one_mem' := hb1
      mul_mem' hx hy := (hb hx _).mp (by rwa [inv_mul_cancel_left])
      inv_mem' hx := by simpa using (hb hx 1).mpr hb1 }
  have hL : Levels f S n K :=
    ⟨hTube, fun _ => Iff.rfl, fun _ hx => (hg hx).2, fun _ hx => (hm hx).2⟩
  exact ⟨n, le_max_left .., K, fun _ hx => (hg hx).1.1,
    hL.matches_of_le fun _ hx => (hg hx).1.2.1⟩

end Frame

/-- Rich supply of local matches. -/
public theorem Rich.assemblyStep : Rich := by
  intro q d hd K hK n
  obtain ⟨f⟩ := Frame.nonempty hd
  obtain ⟨m,h,g,hg,hM⟩ := f.shrink K hK n
  exact ⟨m,h,f.g,g,hg,hM⟩

end OAI.NumberTheory.Transcendence.Modularity.JL.Match
