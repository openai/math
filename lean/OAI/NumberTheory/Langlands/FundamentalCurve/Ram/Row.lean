module

public import OAI.NumberTheory.Langlands.GaloisBasic
public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import OAI.NumberTheory.Langlands.Uniformizer
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.PlacesGalois

import Mathlib.FieldTheory.Galois.Infinite
import OAI.NumberTheory.Langlands.ClosureHom.OfIntermediate
import OAI.NumberTheory.Langlands.InertiaIndex
import OAI.NumberTheory.Langlands.LocalFieldFinite
import OAI.NumberTheory.Langlands.InertiaAction

/-! # Quadratic probes, the local switch, and rows -/

/-!
Elementary probes, especially quadratic.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ram

open Set Filter
open scoped Topology

abbrev Bit := ℤˣ

theorem bit (x : Bit) : x = 1 ∨ x = -1 := Int.units_eq_one_or x

section
variable {A : Type} [Group A] [TopologicalSpace A]

/-- Locally constant, multiplicative on the indicated subgroup.
Out-of-subgroup readings are irrelevant. -/
structure Probe (N : Subgroup A) (Z : Type) [CommGroup Z] where
  val : A → Z
  mul {x y} : x ∈ N → y ∈ N → val (x * y) = val x * val y
  near (x : A) : ∀ᶠ y in 𝓝 x, val y = val x

namespace Probe

variable {N : Subgroup A} {Z : Type} [CommGroup Z] (f k : Probe N Z)

theorem one : f.val 1 = 1 :=
  mul_left_cancel <| by rw [← f.mul N.one_mem N.one_mem, mul_one, mul_one]

theorem inv {x} (hx : x ∈ N) : f.val x⁻¹ = (f.val x)⁻¹ := by
  apply mul_left_cancel (a := f.val x)
  rw [← f.mul hx (N.inv_mem hx), mul_inv_cancel, mul_inv_cancel, f.one]

theorem conj {x y} (hx : x ∈ N) (hy : y ∈ N) :
    f.val (x*y*x⁻¹) = f.val y := by
  rw [f.mul (N.mul_mem hx hy) (N.inv_mem hx), f.mul hx hy, f.inv hx, mul_comm _ (f.val y),
    mul_inv_cancel_right]

def ker : Subgroup A where
  carrier := {x | x ∈ N ∧ f.val x = 1}
  one_mem' := ⟨N.one_mem, f.one⟩
  mul_mem' := fun ⟨hx, h⟩ ⟨hy, k⟩ => ⟨N.mul_mem hx hy, by rw [f.mul hx hy, h, k, mul_one]⟩
  inv_mem' := fun ⟨hx, h⟩ => ⟨N.inv_mem hx, by rw [f.inv hx, h, inv_one]⟩

theorem mem_ker (x : A) : x ∈ f.ker ↔ x ∈ N ∧ f.val x = 1 := Iff.rfl

theorem isOpen (h : IsOpen (N : Set A)) : IsOpen (f.ker : Set A) := by
  refine h.inter (isOpen_iff_mem_nhds.mpr ?_ : IsOpen {x | f.val x = 1})
  exact fun x hx => (f.near x).mono fun _ e => e.trans hx

theorem isClosed (h : IsClosed (N : Set A)) : IsClosed (f.ker : Set A) := by
  refine h.inter (show IsClosed {x | f.val x = 1} from ⟨isOpen_iff_mem_nhds.mpr ?_⟩)
  exact fun x hx => (f.near x).mono fun _ e h => hx (e.symm.trans h)

def ratio : Probe N Z where
  val x := f.val x / k.val x
  mul hx hy := by rw [f.mul hx hy, k.mul hx hy, div_mul_div_comm]
  near x := by
    filter_upwards [f.near x, k.near x] with _ h k
    rw [h, k]

def pre {B : Type} [Group B] [TopologicalSpace B] {M : Subgroup B}
    (u : B → A) (um : ∀ x y, u (x*y) = u x * u y) (uc : Continuous u)
    (mu : ∀ x ∈ M, u x ∈ N) : Probe M Z where
  val x := f.val (u x)
  mul hx hy := by rw [um, f.mul (mu _ hx) (mu _ hy)]
  near x := uc.continuousAt.eventually (f.near (u x))

end Probe
end

variable {K : Type} [Field K]

def Fixed (N : Subgroup (AbsGal K)) (x : AlgClosure K) : Prop :=
  ∀ σ ∈ N, σ x = x

theorem separates [PerfectField K] {N : Subgroup (AbsGal K)}
    (h : IsClosed (N : Set (AbsGal K))) {σ} (n : σ ∉ N) :
    ∃ x, Fixed N x ∧ σ x ≠ x := by
  have e : (IntermediateField.fixedField N).fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, h⟩
  rw [← e, IntermediateField.mem_fixingSubgroup_iff] at n
  push Not at n
  obtain ⟨x,hx,m⟩ := n
  exact ⟨x, (IntermediateField.mem_fixedField_iff ..).mp hx, m⟩

private theorem agree_near (σ : AbsGal K) (x : AlgClosure K) :
    ∀ᶠ τ in 𝓝 σ, τ x = σ x := by
  let I := MulAction.stabilizer (AbsGal K) x
  have e : ∀ᶠ g in 𝓝 (σ⁻¹ * σ), g ∈ I :=
    (stabilizer_isOpen_of_isIntegral x).mem_nhds (by rw [inv_mul_cancel]; exact I.one_mem)
  have c := (continuous_const.mul continuous_id).continuousAt.eventually e
  filter_upwards [c] with τ h
  change σ⁻¹ * τ ∈ I at h
  unfold I at h
  rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at h
  exact h

variable {N : Subgroup (AbsGal K)}

theorem Fixed.sign {x : AlgClosure K} (h : Fixed N (x^2)) {σ} (hs : σ ∈ N) :
    σ x = x ∨ σ x = -x := sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, h σ hs])

open Classical in
def signProbe (x : AlgClosure K) (h : Fixed N (x^2)) : Probe N Bit where
  val σ := if σ x = x then 1 else -1
  near σ := by
    filter_upwards [agree_near σ x] with _ e
    rw [e]
  mul {σ τ} hs ht := by
    rw [AlgEquiv.mul_apply]
    by_cases t : τ x = x
    · rw [ite_eq_left t, t, mul_one]
    · rw [ite_eq_right t]
      by_cases s : σ x = x
      · have m : σ (τ x) ≠ x := fun eq => t (σ.injective (eq.trans s.symm))
        rw [ite_eq_right m, ite_eq_left s, one_mul]
      · rw [ite_eq_right s, (h.sign ht).resolve_left t, map_neg,
          (h.sign hs).resolve_left s, neg_neg, ite_eq_left rfl]
        decide

theorem signProbe_one (x : AlgClosure K) (h : Fixed N (x^2)) (σ) :
    (signProbe x h).val σ = 1 ↔ σ x = x := by
  have : (-1 : Bit) ≠ 1 := by decide
  simp [signProbe, this]

theorem Probe.eigen [CharZero K] (f : Probe N Bit) (h : IsClosed (N : Set (AbsGal K))) :
    ∃ y : AlgClosure K, y ≠ 0 ∧ Fixed N (y^2) ∧ ∀ σ ∈ N, (σ y = y ↔ f.val σ = 1) := by
  by_cases all : ∀ σ ∈ N, f.val σ = 1
  · exact ⟨1, one_ne_zero, fun _ _ => by simp, fun σ h => by simp [all σ h]⟩
  push Not at all
  obtain ⟨s, hs, ns⟩ := all
  obtain ⟨x, hx, e⟩ := separates (f.isClosed h) (show s ∉ f.ker from fun h => ns h.2)
  have same {a b} (ha : a ∈ N) (hb : b ∈ N) (ab : f.val a = f.val b) : a x = b x := by
    have m : b⁻¹ * a ∈ f.ker :=
      ⟨N.mul_mem (N.inv_mem hb) ha, by
        rw [f.mul (N.inv_mem hb) ha, f.inv hb, ab, inv_mul_cancel]⟩
    simpa [← AlgEquiv.mul_apply] using congrArg b (hx _ m)
  let y := s x - x
  have yn : y ≠ 0 := sub_ne_zero.mpr e
  have calc' σ (h : σ ∈ N) : (σ y)^2 = y^2 ∧ (σ y = y ↔ f.val σ = 1) := by
    by_cases hy : f.val σ = 1
    · have ey : σ y = y := by
        unfold y
        rw [map_sub, hx σ ⟨h,hy⟩, ← AlgEquiv.mul_apply, same (N.mul_mem h hs) hs]
        rw [f.mul h hs, hy, one_mul]
      simp [ey, hy]
    · have s' := (bit _).resolve_left ns
      have σ' := (bit _).resolve_left hy
      have ey : σ y = -y := by
        unfold y
        rw [map_sub, ← AlgEquiv.mul_apply, hx _ ⟨N.mul_mem h hs, ?_⟩,
          same h hs (σ'.trans s'.symm), neg_sub]
        rw [f.mul h hs, s', σ']; decide
      simp [ey, hy, neg_eq_self, yn]
  exact ⟨y, yn, fun σ h => by rw [map_pow, (calc' σ h).1], fun σ h => (calc' σ h).2⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Ram

end
end

/-!
An inertia element detecting all quadratic probes on inertia (odd residue
characteristic).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ram

open Set Filter
open scoped Topology

open AbsGal

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

open IntermediateField

private theorem lattice {x : AlgClosure K} (hx : Fixed (inertia K) x) (x0 : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ = ‖(uniformizer K : K)‖ ^ n := by
  let L := K⟮x⟯
  have : FiniteDimensional K L :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have sub : L ≤ fixedField (inertia K) :=
    adjoin_simple_le_iff.mpr ((mem_fixedField_iff ..).mpr hx)
  have e : ramIndex K L = 1 := by
    rw [← (ClosureHom.ofIntermediate L).inertia_le_range (continuous_algebraMap K L),
      ClosureHom.ofIntermediate_range]
    exact fun σ h => (IntermediateField.mem_fixingSubgroup_iff ..).mpr fun x hx =>
      (mem_fixedField_iff ..).mp (sub hx) σ h
  let x' : L := ⟨x, mem_adjoin_simple_self K x⟩
  have nz : x' ≠ 0 := fun h => x0 (congrArg Subtype.val h)
  refine ⟨ordInt x', ?_⟩
  rw [norm_uniformizer_eq K L, e, pow_one]
  exact (isUnif_uniformizer L).norm_eq_zpow nz

private theorem unit (h2 : ‖(2 : K)‖ = 1)
    {x : AlgClosure K} (hx : Fixed (inertia K) (x^2)) (n : ‖x‖ = 1) :
    Fixed (inertia K) x := by
  intro σ h
  refine (hx.sign h).resolve_right fun e => ?_
  have b : ‖σ x - x‖ < 1 := (mem_inertia_iff K σ).mp h ⟨x, n.le⟩
  rw [e, show -x - x = -(2 * x) by rw [two_mul, neg_add, sub_eq_add_neg],
    norm_neg, norm_mul, n, mul_one, ← map_ofNat (algebraMap K (AlgClosure K)) 2,
    norm_algebraMap'', h2] at b
  exact lt_irrefl _ b

variable (K)

private def root : AlgClosure K :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgClosure K) (uniformizer K))
    (Nat.zero_lt_succ 1)).choose

private theorem root_sq : (root K)^2 = algebraMap K (AlgClosure K) (uniformizer K) :=
  (IsAlgClosed.exists_pow_nat_eq _ (Nat.zero_lt_succ 1)).choose_spec

private theorem root_ne : root K ≠ 0 := by
  intro h
  have e := root_sq K
  rw [h, sq, zero_mul] at e
  exact (map_ne_zero _).mpr (uniformizer K).ne_zero e.symm

private theorem root_sq_fixed (σ : AbsGal K) : σ ((root K)^2) = (root K)^2 := by
  rw [root_sq, σ.commutes]

private theorem norm_root : ‖root K‖^2 = ‖(uniformizer K : K)‖ := by
  rw [← norm_pow, root_sq, norm_algebraMap'']

private theorem not_fixed {x : AlgClosure K} (r : ‖x‖^2 = ‖(uniformizer K : K)‖) :
    ¬ Fixed (inertia K) x := by
  intro h
  obtain ⟨n,en⟩ := lattice h (by
    intro hx
    exact (uniformizer K).ne_zero (norm_eq_zero.mp (by rw [← r, hx, norm_zero, sq, zero_mul])))
  have p := norm_pos_iff.mpr (uniformizer K).ne_zero
  have : n+n = 1 := (zpow_right_strictAnti₀ p (norm_uniformizer_lt_one K)).injective (by
    rw [zpow_add₀ p.ne', ← en, zpow_one, ← sq, r])
  omega

private theorem mover : ∃ τ ∈ inertia K, τ (root K) ≠ root K := by
  have h := not_fixed K (norm_root K)
  unfold Fixed at h
  push Not at h
  exact h

def switch : AbsGal K := (mover K).choose

theorem switch_mem : switch K ∈ inertia K := (mover K).choose_spec.1

private theorem switch_ne : switch K (root K) ≠ root K := (mover K).choose_spec.2

private def spin : Probe (⊤ : Subgroup (AbsGal K)) Bit :=
  signProbe (root K) fun _ _ => root_sq_fixed K _

private theorem spin_one (σ) : (spin K).val σ = 1 ↔ σ (root K) = root K :=
  signProbe_one ..

variable {K} (h2 : ‖(2 : K)‖ = 1)
include h2

private theorem fixes_of_spin {y : AlgClosure K} (hy : Fixed (inertia K) (y^2))
    (y0 : y ≠ 0) {σ} (hs : σ ∈ inertia K) (e : (spin K).val σ = 1) : σ y = y := by
  obtain ⟨n,hn⟩ := lattice hy (pow_ne_zero _ y0)
  -- match absolute value using the root
  let w := y / (root K)^n
  have comm {A : Type} [Field A] (x : A) : (x^n)^2 = (x^2)^n := by
    rw [sq, sq, mul_zpow]

  have hw : Fixed (inertia K) (w^2) := by
    intro τ h
    unfold w
    rw [div_pow, comm, map_div₀, map_zpow₀, hy τ h, root_sq_fixed]
  have nw : ‖w‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
    unfold w
    rw [norm_div, div_pow, norm_zpow, comm, norm_root, ← hn, norm_pow,
      div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr y0)), one_pow]
  have f := unit h2 hw nw σ hs
  unfold w at f
  rw [map_div₀, map_zpow₀, (spin_one ..).mp e] at f
  exact (div_left_inj' (zpow_ne_zero _ (root_ne K))).mp f

variable (f : Probe (inertia K) Bit)

private theorem kernel {σ} (hs : σ ∈ inertia K) (e : (spin K).val σ = 1) :
    f.val σ = 1 := by
  obtain ⟨y,y0,hy,r⟩ := f.eigen (inertia_isClosed K)
  exact (r σ hs).mp (fixes_of_spin h2 hy y0 hs e)

private theorem same {σ τ} (hs : σ ∈ inertia K) (ht : τ ∈ inertia K)
    (e : (spin K).val σ = (spin K).val τ) : f.val σ = f.val τ := by
  have h := kernel h2 f ((inertia K).mul_mem hs ((inertia K).inv_mem ht))
    (by rw [(spin K).mul trivial trivial, (spin K).inv trivial, e, mul_inv_cancel])
  rw [f.mul hs ((inertia K).inv_mem ht), f.inv ht] at h
  exact mul_inv_eq_one.mp h

theorem switch_detect (h : f.val (switch K) = 1) (σ) (hs : σ ∈ inertia K) :
    f.val σ = 1 := by
  rcases bit ((spin K).val σ) with e | e
  · exact kernel h2 f hs e
  · refine (same h2 f hs (switch_mem K) ?_).trans h
    rw [e]
    exact ((bit _).resolve_left (fun b => switch_ne K ((spin_one ..).mp b))).symm

theorem switch_conj (d : AbsGal K) :
    f.val (d * switch K * d⁻¹) = f.val (switch K) :=
  same h2 f (Subgroup.Normal.conj_mem inferInstance _ (switch_mem K) d)
    (switch_mem K) ((spin K).conj trivial trivial)

theorem switch_test (x : AlgClosure K) (hx : Fixed (inertia K) (x^2))
    (b : Bit) (n : ‖x^2‖ = if b = 1 then 1 else ‖(uniformizer K : K)‖) :
    switch K x = x ↔ b = 1 := by
  rw [norm_pow] at n
  constructor
  · intro e
    by_contra h
    rw [ite_eq_right h] at n
    have k := switch_detect h2 (signProbe x hx) ((signProbe_one ..).mpr e)
    exact not_fixed K n (fun σ h => (signProbe_one ..).mp (k σ h))
  · intro h
    rw [ite_eq_left h] at n
    refine unit h2 hx ?_ _ (switch_mem K)
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [n, one_pow])

end OAI.NumberTheory.Langlands.FundamentalCurve.Ram

end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ram

open Set Filter
open scoped Topology

abbrev Γ := AbsGal ℚ

def Good (p : FinPlace ℚ) (H : Subgroup Γ) : Prop :=
  ∀ σ ∈ AbsGal.inertia p.Comp, p.loc.galMap σ ∈ H

def Mild (p : FinPlace ℚ) : Prop := ‖(2 : p.Comp)‖ = 1

def click (p : FinPlace ℚ) : Γ := p.loc.galMap (switch p.Comp)

theorem Good.click {p} {H} (h : Good p H) : Ram.click p ∈ H := h _ (switch_mem _)

variable {G : Type} [Group G] {c : Γ →* G}

structure Cover (c : Γ →* G) : Prop where
  onto : Function.Surjective c
  op : IsOpen (c.ker : Set Γ)

def lift (c : Γ →* G) : G → Γ := Function.invFun c

theorem Cover.lift (hc : Cover c) (g : G) : c (lift c g) = g :=
  Function.rightInverse_invFun hc.onto g

def Split (p : FinPlace ℚ) (c : Γ →* G) : Prop :=
  ∀ σ, p.loc.galMap σ ∈ c.ker

theorem Split.good {p} (h : Split p c) : Good p c.ker := fun σ _ => h σ

/-- Quadratic probe with values in a regular module. -/
structure Row (c : Γ →* G) extends Probe c.ker (G → Bit) where
  shift (γ : Γ) {x} (hx : x ∈ c.ker) (g : G) : val (γ*x*γ⁻¹) g = val x (g * c γ)

theorem conj_ker (γ : Γ) {x} (hx : x ∈ c.ker) : γ*x*γ⁻¹ ∈ c.ker :=
  Subgroup.Normal.conj_mem inferInstance _ hx _

namespace Row

variable (f k : Row c)

theorem normal : f.ker.Normal where
  conj_mem x hx γ := by
    refine ⟨conj_ker γ hx.1, funext fun g => ?_⟩
    rw [f.shift γ hx.1, hx.2]
    rfl

def ratio : Row c where
  toProbe := f.toProbe.ratio k.toProbe
  shift γ x hx g := by
    change f.val _ _ / k.val _ _ = f.val _ _ / k.val _ _
    rw [f.shift _ hx, k.shift _ hx]

theorem ratio_one (x) : (f.ratio k).val x = 1 ↔ f.val x = k.val x := div_eq_one

variable {p : FinPlace ℚ}

private def here (h : Good p c.ker) (g : G) : Probe (AbsGal.inertia p.Comp) Bit where
  val σ := f.val (p.loc.galMap σ) g
  mul hx hy := by rw [map_mul, f.mul (h _ hx) (h _ hy), Pi.mul_apply]
  near x := by
    filter_upwards [p.loc.galMap.continuous.continuousAt.eventually
      (f.near (p.loc.galMap x))] with _ e
    exact congrFun e g

theorem test (m : Mild p) (h : Good p c.ker) :
    Good p f.ker ↔ f.val (click p) = 1 := by
  refine ⟨fun u => u.click.2, fun v σ hs => ⟨h _ hs, funext fun g => ?_⟩⟩
  exact switch_detect m (f.here h g) (congrFun v g) σ hs

theorem test_ratio (m : Mild p) (h : Good p c.ker) :
    Good p (f.ratio k).ker ↔ f.val (click p) = k.val (click p) :=
  ((f.ratio k).test m h).trans (ratio_one ..)

theorem period (m : Mild p) (h : Good p c.ker) (d : AbsGal p.Comp) (g : G) :
    f.val (click p) (g * c (p.loc.galMap d)) = f.val (click p) g := by
  rw [← f.shift _ h.click, click, ← map_inv, ← map_mul, ← map_mul]
  exact switch_conj m (f.here h g) d

end Row

namespace Probe

variable (f : Probe c.ker Bit)

private theorem same {a b} (e : c a = c b) {x} (hx : x ∈ c.ker) :
    f.val (a*x*a⁻¹) = f.val (b*x*b⁻¹) := by
  have h : a*b⁻¹ ∈ c.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, e, mul_inv_cancel]
  rw [← f.conj h (conj_ker b hx)]
  congr 1
  group

variable [Finite G]

def induce (hc : Cover c) : Row c where
  val x g := f.val (lift c g * x * (lift c g)⁻¹)
  mul {x y} hx hy := by
    funext g
    rw [Pi.mul_apply, ← f.mul (conj_ker _ hx) (conj_ker _ hy)]
    congr 1
    group
  shift γ x hx g := by
    rw [show lift c g * (γ*x*γ⁻¹) * (lift c g)⁻¹ =
      lift c g * γ * x * (lift c g * γ)⁻¹ by group]
    exact f.same (by rw [map_mul, hc.lift, hc.lift]) hx
  near x := by
    simp only [funext_iff, eventually_all]
    intro g
    have : Continuous (fun y => lift c g * y * (lift c g)⁻¹) := by fun_prop
    exact this.continuousAt.eventually (f.near _)

end Probe

end OAI.NumberTheory.Langlands.FundamentalCurve.Ram

end
end
