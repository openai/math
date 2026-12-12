module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.BorelMoment
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! # The symmetric cone and its partition of unity -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel.Reduction

open Matrix hiding mul_inv_rev
open scoped Matrix.Norms.Operator


variable {n S : Type} [Fintype n] [Nonempty n] [DecidableEq n]
  [Fintype S] [Nonempty S]

variable {O : Subring (R S)} {M : ℕ}


open scoped Topology ContDiff
open Filter

abbrev Herm (n S : Type) := selfAdjoint (A n S)

def base (g : G n S) : Herm n S :=
  ⟨star g.val * g.val, IsSelfAdjoint.star_mul_self _⟩

variable (n S) in
def cone : Set (Herm n S) := Set.range base

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma base_mem (g : G n S) : base g ∈ cone n S := Set.mem_range_self _

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma continuous_base : Continuous (base : G n S → _) := by unfold base; fun_prop

-- Use the matrix topology when elaborating the operator norm constructions.

attribute [local implicit_reducible] instTopologicalSpaceMatrix
set_option backward.isDefEq.respectTransparency false
section

private lemma cone_aux (E : Type) [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E] :
    let b (g : Eˣ) : selfAdjoint E := ⟨star g.val * g.val, IsSelfAdjoint.star_mul_self _⟩
    IsOpen (Set.range b) ∧ Convex ℝ (Set.range b) ∧
      ∃ f : Set.range b → Eˣ, Continuous f ∧ ∀ x, b (f x) = x := by
  intro b
  have mem (x : selfAdjoint E) : x ∈ Set.range b ↔ IsStrictlyPositive x.val := by
    rw [CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self]
    exact ⟨by rintro ⟨g,rfl⟩; exact ⟨_,g.isUnit,rfl⟩, fun ⟨_,u,e⟩ ↦ ⟨u.unit,Subtype.ext e.symm⟩⟩
  refine ⟨?_,?_,?_⟩
  · have eq : Set.range b = Subtype.val ⁻¹' {x : E | spectrum ℝ x ⊆ Set.Ioi 0} := by
      ext x
      rw [mem, CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos,
        and_iff_right (show IsSelfAdjoint x.val from x.property)]
      rfl
    rw [eq]
    have o := upperHemicontinuous_iff_isOpen_preimage_Iic.mp
      (upperHemicontinuous_spectrum ℝ E) _ (isOpen_Ioi (a := (0:ℝ)))
    exact o.preimage continuous_subtype_val
  · intro x hx y hy s t hs ht st
    rcases hs.eq_or_lt with rfl|p
    · rw [zero_add] at st
      simpa [st]
    rw [mem] at hx hy ⊢
    exact (hx.smul p).add_nonneg (smul_nonneg ht hy.nonneg)
  · have pos (x : Set.range b) := (mem _).mp x.property
    refine ⟨fun x ↦ (CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr (pos x)).unit, ?_, fun x ↦ ?_⟩
    · apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
      exact CFC.continuousOn_sqrt.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) (fun x ↦ (pos x).nonneg)
    · refine Subtype.ext ?_
      change star (CFC.sqrt _) * CFC.sqrt _ = _
      rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ (pos x).nonneg]

variable (n S) in
omit [Nonempty n] [Nonempty S] in
private lemma cone_aux' :
    IsOpen (cone n S) ∧ Convex ℝ (cone n S) ∧
      ∃ f : cone n S → G n S, Continuous f ∧ ∀ x, base (f x) = x :=
  letI := CStarAlgebra.spectralOrder (R S)
  letI := CStarAlgebra.spectralOrderedRing (R S)
  cone_aux (CStarMatrix n n (R S))

end

omit [Nonempty n] [Nonempty S] in
lemma open_cone : IsOpen (cone n S) := (cone_aux' n S).1

omit [Nonempty n] [Nonempty S] in
lemma convex_cone : Convex ℝ (cone n S) := (cone_aux' n S).2.1

omit [Nonempty n] [Nonempty S] in
lemma cone_lift : ∃ f : cone n S → G n S, Continuous f ∧ ∀ x, base (f x) = x :=
  (cone_aux' n S).2.2

def twist (g : G n S) : A n S →L[ℂ] A n S where
  toFun a := star g.val * a * g.val
  map_add' := by intros; simp [mul_add, add_mul]
  map_smul' := by intros; simp
  cont := by fun_prop

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma twist_apply (g : G n S) (a) : twist g a = star g.val * a * g.val := rfl

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma twist_mul (g h : G n S) (a) : twist (g*h) a = twist h (twist g a) := by
  simp [twist_apply,mul_assoc]

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma twist_one (a : A n S) : twist 1 a = a := by simp [twist_apply]

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma twist_star (g : G n S) (a) : twist g (star a) = star (twist g a) := by
  simp [twist_apply,mul_assoc]

omit [Nonempty n] [Nonempty S] in
lemma continuous_twist : Continuous (twist (n := n) (S := S)) := by
  refine continuous_clm_apply.mpr ?_
  intro a
  change Continuous (fun g : G n S ↦ star g.val * a * g.val)
  fun_prop

def move (g : G n S) : Herm n S →L[ℝ] Herm n S where
  toFun a := ⟨twist g a.val, show star _ = _ from by rw [←twist_star, show star a.val = a.val from a.property]⟩
  map_add' x y := Subtype.ext (map_add (twist g) x.val y.val)
  map_smul' c x := Subtype.ext (ContinuousLinearMap.map_smul_of_tower (twist g) c x.val)
  cont := by fun_prop

omit [Nonempty n] [Nonempty S] in
lemma move_val (g : G n S) (x) : (move g x).val = twist g x.val := rfl

omit [Nonempty n] [Nonempty S] in
lemma move_mul (g h : G n S) (x) : move (g*h) x = move h (move g x) :=
  Subtype.ext (twist_mul g h _)

omit [Nonempty n] [Nonempty S] in
lemma move_one (x : Herm n S) : move 1 x = x := Subtype.ext (twist_one _)

omit [Nonempty n] [Nonempty S] in
lemma base_mul (g h : G n S) : base (g*h) = move h (base g) := by
  apply Subtype.ext
  rw [move_val,twist_apply]
  simp [base,mul_assoc]

omit [Nonempty n] [Nonempty S] in
lemma move_cone (g : G n S) : Set.MapsTo (move g) (cone n S) (cone n S) := by
  rintro _ ⟨h,rfl⟩
  rw [←base_mul]
  exact base_mem _

/-! ## Patch coordinates and derivative loss -/

noncomputable def includeH : Herm n S →L[ℝ] A n S where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_subtype_val

scoped instance : FiniteDimensional ℝ (Herm n S) :=
  FiniteDimensional.of_injective includeH.toLinearMap Subtype.val_injective

def coord (i : Index n O M) : Herm n S →L[ℝ] A n S :=
  let a := (i.2.diag S)⁻¹.val
  let L := ContinuousLinearMap.mul ℝ (A n S) a
  L.comp (L.comp (includeH.comp (move i.1.val)))

omit [Nonempty n] [Nonempty S] in
lemma coord_apply (i : Index n O M) (x) :
    coord i x =
      (i.2.diag S)⁻¹.val * ((i.2.diag S)⁻¹.val * (move i.1.val x).val) := rfl

omit [Nonempty n] [Nonempty S] in
lemma coord_base (i : Index n O M) (g : G n S) :
    coord i (base g) = (shape i.2 (g * i.1.val)).val := by
  rw [coord_apply, ← base_mul]
  rfl

def turn (γ : Gamma n O) : Index n O M ≃ Index n O M :=
  Equiv.prodCongr (act γ) (.refl _)

omit [Nonempty n] [Nonempty S] in
lemma coord_turn (γ : Gamma n O) (i : Index n O M) (x) :
    coord i (move (incl n O γ) x) = coord (turn γ i) x := by
  rw [coord_apply, coord_apply, ← move_mul]; rfl

omit [Nonempty n] [Nonempty S] in
lemma coord_move (i : Index n O M) (g : G n S) (x) :
    coord i (move g x) =
      (i.2.diag S)⁻¹.val * twist (body i.2 (g * i.1.val)) x.val * (i.2.diag S).val := by
  rw [coord_apply, ← move_mul, move_val, body, twist_mul (g * _)]
  rw [twist_apply (g := (i.2.diag S)⁻¹), ← Units.coe_star, star_inv, Scale.star_diag]
  simp only [mul_assoc, Units.inv_mul, mul_one]

variable {K : Set (G n S)}

lemma coord_bound (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Index n O M, ∀ g ∈ patch K i, ∀ x,
      ‖coord i (move g x)‖ ≤ B * (i.2.height * ‖x‖) := by
  obtain ⟨P,hP,p⟩ := body_compact hK
  obtain ⟨D,b⟩ := hP.exists_bound_of_continuousOn (f := twist) continuous_twist.continuousOn
  let C := max D 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨Fintype.card n * C, by positivity, fun i g hg x ↦ ?_⟩
  let f := twist (body i.2 (g * i.1.val))
  have bn : ‖f‖ ≤ C := (b _ (p _ _ hg)).trans (le_max_left _ _)
  have l : ‖f x.val‖ ≤ C * ‖x‖ :=
    (f.le_opNorm x.val).trans (mul_le_mul_of_nonneg_right bn (norm_nonneg _))
  rw [coord_move, mul_assoc (Fintype.card n : ℝ), mul_left_comm C]
  refine bound_entry _ _ fun j k ↦ ?_
  rw [Scale.mul_diag, Scale.inv_mul, smul_smul, norm_smul,
      Real.norm_of_nonneg (mul_pos (i.2.pos k) (inv_pos.mpr (i.2.pos j))).le]
  refine mul_le_mul ?_ ((entry_le _ _ _).trans l) (norm_nonneg _) i.2.height_pos.le
  exact (mul_le_of_le_one_right (i.2.pos k).le (inv_le_one_of_one_le₀ (i.2.one_le j))).trans
    (i.2.bound k)

variable (n O M) in
/-- Data for constructing a partition of unity. -/
structure Seed where
  good : Good O
  pos : 0 < M
  K : Set (G n S)
  compact : IsCompact K
  f : A n S → ℝ
  smooth : ContDiff ℝ ∞ f
  nn (x) : 0 ≤ f x
  inside : Function.support f ⊆ Units.val '' K
  large (g : G n S) : ∃ i : Index n O M, 1 ≤ f (coord i (base g))

variable (n) in
lemma exists_seed (h : Good O) : ∃ M, Nonempty (Seed n O M) := by
  have : LocallyCompactSpace (G n S) := lc
  obtain ⟨M,L,p,hL,cov⟩ := patch_cover n h
  obtain ⟨K,hK,sub⟩ := exists_compact_superset hL
  have o : IsOpen (Units.val '' interior K) :=
    Units.isOpenEmbedding_val.isOpenMap _ isOpen_interior
  obtain ⟨f,supp,df,r⟩ := o.exists_contDiff_support_eq (n := ⊤)
  have nn (x) := (r (Set.mem_range_self x)).1
  have ne : L.Nonempty := by obtain ⟨v,-,d,e⟩ := cov 1; exact ⟨_,e⟩
  obtain ⟨x,hx,mn⟩ := (hL.image Units.continuous_val).exists_isMinOn
    (ne.image _) df.continuous.continuousOn
  have px : 0 < f x :=
    (nn x).lt_of_ne (Ne.symm (show x ∈ Function.support f from supp ▸ Set.image_mono sub hx))
  refine ⟨M, ⟨⟨h,p,K,hK,fun y ↦ f y / f x, df.div_const _,fun y ↦ div_nonneg (nn y) px.le,
    ?_,?_⟩⟩⟩
  · intro y hy
    refine Set.image_mono interior_subset ?_
    rw [←supp]
    exact fun e ↦ hy (by dsimp; rw [e,zero_div])
  · intro g
    obtain ⟨v,hv,d,e⟩ := cov g
    refine ⟨(⟨v,hv⟩,d), ?_⟩
    rw [coord_base, one_le_div px]
    exact mn (Set.mem_image_of_mem _ e)

namespace Seed

variable (s : Seed n O M)

def bump (i : Index n O M) (x : Herm n S) : ℝ := s.f (coord i x)

def mass (x : Herm n S) : ℝ := ∑' i, s.bump i x

def part (i : Index n O M) (x : Herm n S) : ℝ := s.bump i x / s.mass x

omit [Nonempty n] [Nonempty S] in
lemma smooth_bump (i) : ContDiff ℝ ∞ (s.bump i) := s.smooth.comp (coord i).contDiff

/-- All patches through the point (including their boundary). -/
def live (x : Herm n S) : Set (Index n O M) :=
  {i | coord i x ∈ Units.val '' s.K}

omit [Nonempty n] [Nonempty S] in
lemma live_base (g : G n S) (i) : i ∈ s.live (base g) ↔ g ∈ patch s.K i := by
  change coord i _ ∈ Units.val '' s.K ↔ _
  rw [coord_base, Units.val_injective.mem_set_image]
  rfl

omit [Nonempty n] [Nonempty S] in
lemma bump_zero {x i} (h : i ∉ s.live x) : s.bump i x = 0 := by
  by_contra ne
  exact h (s.inside (show coord i x ∈ Function.support s.f from ne))

omit [Nonempty n] [Nonempty S] in
lemma has_large {x} (hx : x ∈ cone n S) : ∃ i ∈ s.live x, 1 ≤ s.bump i x := by
  obtain ⟨g,rfl⟩ := hx
  obtain ⟨i,b⟩ := s.large g
  exact ⟨i, by_contra fun h ↦ (zero_lt_one.trans_le b).ne' (s.bump_zero h), b⟩

omit [Nonempty n] [Nonempty S] in
lemma cover (g : G n S) : ∃ i : Index n O M, g ∈ patch s.K i := by
  obtain ⟨i,h,-⟩ := s.has_large (base_mem g)
  exact ⟨i,(s.live_base g i).mp h⟩

lemma live_card : ∃ B : ℕ, ∀ x ∈ cone n S, (s.live x).encard ≤ B := by
  obtain ⟨B,b⟩ := point_card s.good s.pos s.compact
  refine ⟨B,?_⟩
  rintro _ ⟨g,rfl⟩
  exact le_trans (Set.encard_mono (fun i hi ↦ (s.live_base g i).mp hi)) (b g)

lemma live_finite {x} (hx : x ∈ cone n S) : (s.live x).Finite :=
  let ⟨_,b⟩ := s.live_card
  Set.finite_of_encard_le_coe (b x hx)

omit [Nonempty n] [Nonempty S] in
lemma off_near {x i} (h : i ∉ s.live x) : ∀ᶠ y in 𝓝 x, i ∉ s.live y :=
  ((s.compact.image Units.continuous_val).isClosed.preimage
    (coord i).continuous).isOpen_compl.mem_nhds h

lemma live_near {x} (hx : x ∈ cone n S) : ∀ᶠ y in 𝓝 x, s.live y ⊆ s.live x := by
  obtain ⟨i,-,p⟩ := s.has_large hx
  obtain ⟨_,b⟩ := neighbors_card s.good s.pos s.compact
  let N := neighbors s.K i
  have f : N.Finite := Set.finite_of_encard_le_coe (b i)
  have a : ∀ᶠ y in 𝓝 x, ∀ j ∈ N \ s.live x, j ∉ s.live y :=
    (eventually_all_finite f.sdiff).mpr fun _ h ↦ s.off_near h.2
  filter_upwards [a,open_cone.mem_nhds hx,(s.smooth_bump i).continuous.continuousAt.eventually_ne
    (zero_lt_one.trans_le p).ne'] with y off hy b j hj
  have hi : i ∈ s.live y := by_contra fun h ↦ b (s.bump_zero h)
  obtain ⟨g,rfl⟩ := hy
  have m : j ∈ N := ⟨g,(s.live_base g i).mp hi,(s.live_base g j).mp hj⟩
  exact by_contra fun h ↦ off j ⟨m,h⟩ hj

omit [Nonempty n] [Nonempty S] in
lemma mass_eq {x} (I : Finset (Index n O M)) (hi : s.live x ⊆ I) :
    s.mass x = ∑ i ∈ I, s.bump i x :=
  tsum_eq_sum fun _ h ↦ s.bump_zero (fun e ↦ h (hi e))

lemma mass_near {x} (hx : x ∈ cone n S) :
    s.mass =ᶠ[𝓝 x] fun y ↦ ∑ i ∈ (s.live_finite hx).toFinset, s.bump i y :=
  (s.live_near hx).mono fun _ h ↦ s.mass_eq _ (by simpa)

lemma smooth_mass {x} (hx : x ∈ cone n S) : ContDiffAt ℝ ∞ s.mass x := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (s.mass_near hx)
  exact ContDiffAt.sum fun i _ ↦ (s.smooth_bump i).contDiffAt

omit [Nonempty n] [Nonempty S] in
lemma bump_nn (i x) : 0 ≤ s.bump i x := s.nn _

lemma bump_mass {x} (hx : x ∈ cone n S) (i) : s.bump i x ≤ s.mass x := by
  classical
  let I := insert i (s.live_finite hx).toFinset
  rw [s.mass_eq I (by simp [I])]
  exact Finset.single_le_sum (f := fun i ↦ s.bump i x) (fun i _ ↦ s.bump_nn i x)
    (Finset.mem_insert_self _ _)

lemma one_mass {x} (hx : x ∈ cone n S) : 1 ≤ s.mass x :=
  let ⟨_,_,b⟩ := s.has_large hx
  b.trans (s.bump_mass hx _)

lemma mass_pos {x} (hx : x ∈ cone n S) : 0 < s.mass x := zero_lt_one.trans_le (s.one_mass hx)

lemma smooth_part {x} (hx : x ∈ cone n S) (i) : ContDiffAt ℝ ∞ (s.part i) x :=
  (s.smooth_bump i).contDiffAt.div (s.smooth_mass hx) (s.mass_pos hx).ne'

lemma part_norm {x} (hx : x ∈ cone n S) (i) : ‖s.part i x‖ ≤ 1 := by
  rw [part, Real.norm_of_nonneg (div_nonneg (s.bump_nn _ _) (s.mass_pos hx).le),
    div_le_one (s.mass_pos hx)]
  exact s.bump_mass hx i

lemma part_sum {x} (hx : x ∈ cone n S) {I : Finset (Index n O M)} (hi : s.live x ⊆ I) :
    ∑ i ∈ I, s.part i x = 1 := by
  unfold part
  rw [← Finset.sum_div, ← s.mass_eq I hi, div_self (s.mass_pos hx).ne']

omit [Nonempty n] [Nonempty S] in
lemma part_zero {x i} (h : i ∉ s.live x) : s.part i x = 0 := by simp [part,s.bump_zero h]

omit [Nonempty n] [Nonempty S] in
lemma bump_turn (γ : Gamma n O) (i) (x) :
    s.bump i (move (incl n O γ) x) = s.bump (turn γ i) x := by
  unfold bump; rw [coord_turn]

omit [Nonempty n] [Nonempty S] in
lemma part_turn (γ : Gamma n O) (i) (x) :
    s.part i (move (incl n O γ) x) = s.part (turn γ i) x := by
  unfold part mass
  simp only [s.bump_turn]
  rw [(turn γ).tsum_eq (fun i ↦ s.bump i x)]

omit [Nonempty n] [Nonempty S] in
lemma bump_deriv_zero {x i} (h : i ∉ s.live x) : fderiv ℝ (s.bump i) x = 0 := by
  have e : s.bump i =ᶠ[𝓝 x] 0 := (s.off_near h).mono fun _ h ↦ s.bump_zero h
  rw [e.fderiv_eq]; simp

omit [Nonempty n] [Nonempty S] in
lemma part_deriv_zero {x i} (h : i ∉ s.live x) : fderiv ℝ (s.part i) x = 0 := by
  have e : s.part i =ᶠ[𝓝 x] 0 := (s.off_near h).mono fun _ h ↦ s.part_zero h
  rw [e.fderiv_eq]; simp

/-! ## Uniform derivative bounds -/

lemma bump_deriv_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Index n O M, ∀ g ∈ patch s.K i, ∀ j v,
      ‖fderiv ℝ (s.bump j) (base g) (move g v)‖ ≤ B * (i.2.height * ‖v‖) := by
  obtain ⟨D,b⟩ := (s.compact.image Units.continuous_val).exists_bound_of_continuousOn
    (s.smooth.continuous_fderiv (by simp)).continuousOn
  obtain ⟨C,hC,c⟩ := coord_bound (O := O) (M := M) s.compact
  obtain ⟨L,hL,l⟩ := height_bound s.good s.pos s.compact (isCompact_singleton (x := 1))
  refine ⟨|D| * (C*L), by positivity, fun i g hi j v ↦ ?_⟩
  by_cases h : j ∈ s.live (base g)
  · have hj := (s.live_base g j).mp h
    have wt := l i j g hi 1 rfl (by simpa)
    rw [show s.bump j = s.f ∘ coord j from rfl, fderiv_comp _
      (s.smooth.differentiable (by simp) _) (coord j).differentiableAt, (coord j).fderiv,
      ContinuousLinearMap.comp_apply, mul_assoc]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((b _ h).trans (le_abs_self D))
      ((c j g hj v).trans ?_) (norm_nonneg _) (abs_nonneg _))
    rw [mul_assoc, ←mul_assoc L]
    gcongr
  · rw [s.bump_deriv_zero h, _root_.zero_apply, norm_zero]
    have := i.2.height_pos
    positivity

lemma mass_deriv_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Index n O M, ∀ g ∈ patch s.K i, ∀ v,
      ‖fderiv ℝ s.mass (base g) (move g v)‖ ≤ B * (i.2.height * ‖v‖) := by
  obtain ⟨C,hC,c⟩ := s.bump_deriv_bound
  obtain ⟨N,n⟩ := s.live_card
  refine ⟨N*C, by positivity, fun i g hi v ↦ ?_⟩
  have l := n _ (base_mem g)
  rw [(s.live_finite (base_mem g)).encard_eq_coe_toFinset_card, Nat.cast_le] at l
  rw [(s.mass_near (base_mem g)).fderiv_eq, fderiv_fun_sum (fun j _ ↦
      (s.smooth_bump j).differentiable (by simp) _),
      _root_.sum_apply, mul_assoc]
  apply (norm_sum_le_of_le _ (fun j _ ↦ c i g hi j v)).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l)
    (mul_nonneg hC (mul_nonneg i.2.height_pos.le (norm_nonneg _)))

lemma deriv_part_le {x} (hx : x ∈ cone n S) (j) (u) :
    ‖fderiv ℝ (s.part j) x u‖ ≤
      ‖fderiv ℝ (s.bump j) x u‖ + ‖fderiv ℝ s.mass x u‖ := by
  have e : s.bump j =ᶠ[𝓝 x] s.part j * s.mass :=
    (eventually_mem_set.mpr (open_cone.mem_nhds hx)).mono fun y hy ↦ (div_mul_cancel₀ _ (s.mass_pos hy).ne').symm
  rw [e.fderiv_eq, fderiv_mul ((s.smooth_part hx j).differentiableAt (by simp))
    ((s.smooth_mass hx).differentiableAt (by simp))]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  let a := s.part j x * fderiv ℝ s.mass x u
  calc
    _ ≤ ‖s.mass x * fderiv ℝ (s.part j) x u‖ := by
      rw [norm_mul, Real.norm_of_nonneg (s.mass_pos hx).le]
      exact le_mul_of_one_le_left (norm_nonneg _) (s.one_mass hx)
    _ ≤ ‖a + s.mass x * fderiv ℝ (s.part j) x u‖ + ‖a‖ := by
      simpa using norm_sub_le (a + s.mass x * fderiv ℝ (s.part j) x u) a
    _ ≤ _ := add_le_add le_rfl (by
      rw [show a = _*_ from rfl, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (s.part_norm hx j))

lemma part_deriv_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Index n O M, ∀ g ∈ patch s.K i, ∀ j v,
      ‖fderiv ℝ (s.part j) (base g) (move g v)‖ ≤ B * i.2.height * ‖v‖ := by
  obtain ⟨C,hC,c⟩ := s.bump_deriv_bound
  obtain ⟨D,hD,d⟩ := s.mass_deriv_bound
  refine ⟨C+D, by positivity, fun i g hi j v ↦ ?_⟩
  rw [mul_assoc, add_mul]
  exact (s.deriv_part_le (base_mem g) _ _).trans (add_le_add (c i g hi j v) (d i g hi v))

end Seed

/-! ## Complexifying the differentials -/

omit [Fintype n] [Nonempty n] [DecidableEq n] [Nonempty S] in
lemma via_herm {f g : A n S →L[ℂ] ℂ}
    (e : ∀ x : Herm n S, f x.val = g x.val) : f = g := by
  refine ContinuousLinearMap.ext fun a ↦ ?_
  rw [← realPart_add_I_smul_imaginaryPart a, map_add, map_add, map_smul, map_smul, e, e]

omit [Nonempty n] [DecidableEq n] [Nonempty S] in
lemma exists_complexify (f : Herm n S →L[ℝ] ℝ) :
    ∃ F : A n S →L[ℂ] ℂ, ∀ x : Herm n S, F x.val = f x := by
  let g : Module.Dual ℝ (A n S) := f.toLinearMap.comp realPart
  refine ⟨LinearMap.toContinuousLinearMap (Module.Dual.extendRCLike g), fun x ↦ ?_⟩
  change g.extendRCLike _ = (_ : ℂ)
  rw [Module.Dual.extendRCLike_apply]
  simp [g]

def complexify : (Herm n S →L[ℝ] ℝ) →L[ℝ] (A n S →L[ℂ] ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun f := (exists_complexify f).choose
    map_add' f g := via_herm fun x ↦ by
      rw [_root_.add_apply, (exists_complexify _).choose_spec,
        (exists_complexify _).choose_spec, (exists_complexify _).choose_spec]
      simp
    map_smul' c f := via_herm fun x ↦ by
      rw [_root_.smul_apply, (exists_complexify _).choose_spec,
        (exists_complexify _).choose_spec]
      simp
  }

omit [Nonempty n] [DecidableEq n] [Nonempty S] in
lemma complexify_val (f : Herm n S →L[ℝ] ℝ) (x : Herm n S) :
    complexify f x.val = f x := (exists_complexify f).choose_spec x

omit [Nonempty n] [Nonempty S] in
lemma complexify_move (f : Herm n S →L[ℝ] ℝ) (g : G n S) :
    complexify (f.comp (move g)) = (complexify f).comp (twist g) := by
  refine via_herm fun x ↦ ?_
  rw [complexify_val, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← move_val, complexify_val]

namespace Seed

variable (s : Seed n O M)

def dp (i : Index n O M) (x : Herm n S) : A n S →L[ℂ] ℂ :=
  complexify (fderiv ℝ (s.part i) x)

omit [Nonempty n] [Nonempty S] in
lemma dp_val (i x) (v : Herm n S) :
    s.dp i x v.val = fderiv ℝ (s.part i) x v := complexify_val _ _

omit [Nonempty n] [Nonempty S] in
lemma dp_zero {x i} (h : i ∉ s.live x) : s.dp i x = 0 := by
  rw [dp, s.part_deriv_zero h, map_zero]

lemma deriv_turn (γ : Gamma n O) (i) {x} (hx : x ∈ cone n S) :
    (fderiv ℝ (s.part i) (move (incl n O γ) x)).comp (move (incl n O γ)) =
      fderiv ℝ (s.part (turn γ i)) x := by
  rw [← show s.part i ∘ move (incl n O γ) = s.part (turn γ i) from funext (s.part_turn γ i),
    fderiv_comp _ ((s.smooth_part (move_cone _ hx) _).differentiableAt (by simp))
      (move (incl n O γ)).differentiableAt, (move (incl n O γ)).fderiv]

lemma dp_turn (γ : Gamma n O) (i) {x} (hx : x ∈ cone n S) :
    (s.dp i (move (incl n O γ) x)).comp (twist (incl n O γ)) = s.dp (turn γ i) x := by
  rw [dp, dp, ← complexify_move, s.deriv_turn _ _ hx]

lemma dp_cont (i) : ContinuousOn (s.dp i) (cone n S) :=
  fun _ hx ↦ (complexify.continuous.continuousAt.comp
    ((s.smooth_part hx i).continuousAt_fderiv (by simp))).continuousWithinAt

lemma deriv_sum {x} (hx : x ∈ cone n S) {I : Finset (Index n O M)} (hi : s.live x ⊆ I) :
    ∑ i ∈ I, fderiv ℝ (s.part i) x = 0 := by
  have e : (fun y ↦ ∑ i ∈ I, s.part i y) =ᶠ[𝓝 x] (fun _ ↦ 1) := by
    filter_upwards [s.live_near hx, open_cone.mem_nhds hx] with y sub hy
    exact s.part_sum hy (sub.trans hi)
  rw [← fderiv_fun_sum (fun i _ ↦ (s.smooth_part hx i).differentiableAt (by simp)), e.fderiv_eq]
  simp

lemma dp_sum {x} (hx : x ∈ cone n S) {I : Finset (Index n O M)} (hi : s.live x ⊆ I) :
    ∑ i ∈ I, s.dp i x = 0 := by
  unfold dp
  rw [← map_sum, s.deriv_sum hx hi, map_zero]

variable (n S) in
omit [Nonempty n] [DecidableEq n] [Nonempty S] in
lemma complexify_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖complexify (n := n) (S := S) x‖ ≤ D * ‖x‖ := by
  let re := LinearMap.toContinuousLinearMap (realPart (A := A n S))
  let im := LinearMap.toContinuousLinearMap (imaginaryPart (A := A n S))
  refine ⟨‖re‖+‖im‖, by positivity, fun f ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun a ↦ ?_)⟩
  have e : (re a).val + Complex.I • (im a).val = a := realPart_add_I_smul_imaginaryPart a
  calc
    _ = ‖(f (re a):ℂ) + Complex.I • (f (im a):ℂ)‖ := by
      conv_lhs => rw [←e,map_add,map_smul,complexify_val,complexify_val]
    _ ≤ _ := by
      apply (norm_add_le _ _).trans
      rw [norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        mul_comm _ ‖f‖, mul_assoc, add_mul, mul_add]
      exact add_le_add (f.le_opNorm_of_le (re.le_opNorm a)) (f.le_opNorm_of_le (im.le_opNorm a))
lemma dp_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Index n O M, ∀ g ∈ patch s.K i, ∀ j,
      ‖(s.dp j (base g)).comp (twist g)‖ ≤ B * i.2.height := by
  obtain ⟨C,hC,c⟩ := s.part_deriv_bound
  obtain ⟨D,hD,d⟩ := complexify_bound n S
  refine ⟨D * C, by positivity, fun i g hi j ↦ ?_⟩
  rw [dp, ← complexify_move, mul_assoc]
  apply (d _).trans
  refine mul_le_mul_of_nonneg_left ?_ hD
  exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC i.2.height_pos.le) (c i g hi j)

lemma live_compact {L : Set (Herm n S)} (hL : IsCompact L) (inc : L ⊆ cone n S) :
    ∃ I : Finset (Index n O M), ∀ x ∈ L, s.live x ⊆ I := by
  obtain ⟨t,sub,cov⟩ := hL.elim_nhds_subcover
    (fun y ↦ {x | s.live x ⊆ s.live y}) (fun y hy ↦ s.live_near (inc hy))
  have f := t.finite_toSet.biUnion (fun y hy ↦ s.live_finite (inc (sub y hy)))
  refine ⟨f.toFinset, fun x hx ↦ ?_⟩
  obtain ⟨y,hy,i⟩ := Set.mem_iUnion₂.mp (cov hx)
  exact fun _ h ↦ f.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨y,hy,i h⟩)

def tag (i : Index n O M) : Global n O := label s.pos i.1

omit [Nonempty n] [Nonempty S] in
lemma tag_turn (γ : Gamma n O) (i) :
    s.tag (turn γ i) = s.tag i * γ.val⁻¹ := label_act s.pos γ _

lemma ratio_finite :
    ∃ T : Set (Global n O), T.Finite ∧ ∀ x ∈ cone n S, ∀ i ∈ s.live x, ∀ j ∈ s.live x,
      s.tag i * (s.tag j)⁻¹ ∈ T := by
  obtain ⟨U,f,t⟩ := neighbors_finite_transition s.good s.pos s.compact
  refine ⟨_, f.preimage Subtype.val_injective.injOn, ?_⟩
  rintro _ ⟨g,rfl⟩ i hi j hj
  change _ * j.1.val⁻¹⁻¹ ∈ U
  rw [inv_inv]
  exact t i j ⟨_,(s.live_base _ _).mp hi,(s.live_base _ _).mp hj⟩

lemma cocycle_bound {ι : Type} [Finite ι] [Nonempty ι] (c : (ι → Global n O) → ℂ)
    (hc : ∀ z g, c (fun i ↦ z i * g) = c z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ cone n S, ∀ w : ι → Index n O M, (∀ i, w i ∈ s.live x) →
      ‖c (fun i ↦ s.tag (w i))‖ ≤ B := by
  inhabit ι
  obtain ⟨T,f,r⟩ := s.ratio_finite
  obtain ⟨B,b⟩ := ((Set.Finite.pi' (fun _ : ι ↦ f)).image (fun z ↦ ‖c z‖)).bddAbove
  refine ⟨|B|, abs_nonneg _, fun x hx w hw ↦ ?_⟩
  rw [← hc _ ((s.tag (w default))⁻¹)]
  exact (b (Set.mem_image_of_mem _ (fun i ↦ r _ hx _ (hw _) _ (hw _)))).trans (le_abs_self B)

end Seed

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel.Reduction
