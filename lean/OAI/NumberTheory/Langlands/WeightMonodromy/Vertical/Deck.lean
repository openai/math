module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Grid
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Scale
import Mathlib.GroupTheory.Index

/-!
# Label geometry for vertical scenes

A coarse quotient controls frames. Each requested coarse label has a side with that
whole coarse fiber. Side meshes have horizontal spans prescribed independently
of the requested radius; we can identify the meshes literally upon shifting.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

open Incidence

/-- Label map with a coarse quotient and chosen lifts of small labels. -/
structure Deck (G L K : Type) [Group G] [Group L] [Group K] where
  lab : G →* L
  base : L →* K
  onto : Function.Surjective base
  t : base.ker → G
  lab_t (i) : lab (t i) = i.val

namespace Deck

variable {G L K : Type} [Group G] [Group L] [Group K] (d : Deck G L K)

abbrev Tag := ↥d.base.ker

def key (g : G) := d.base (d.lab g)

/-- Coarse frame agreement: moving by σ at a label over g lands over ψg. -/
theorem base_act {σ ψ g : G} (he : d.key σ = d.key ψ)
    {l : L} (hl : d.base l = d.key g) :
    d.base (d.lab σ * l) = d.key (ψ * g) := by
  unfold key at *
  rw [map_mul, hl, he, map_mul, map_mul]

/-- Induced permutation (as function) on tags. -/
def turn (σ ψ g : G) (he : d.key σ = d.key ψ) (i : d.Tag) : d.Tag :=
  ⟨(d.lab (ψ * g))⁻¹ * (d.lab σ * (d.lab g * i.val)),
    by
      rw [MonoidHom.mem_ker, map_mul, map_inv, d.base_act (g := g) he]
      · simp [key]
      · simp [key, show d.base i.val = 1 from i.property]⟩


theorem lab_turn (σ ψ g : G) (he) (i : d.Tag) :
    d.lab (ψ * g * d.t (d.turn σ ψ g he i)) =
      d.lab (σ * (g * d.t i)) := by
  rw [map_mul, d.lab_t, map_mul d.lab σ, map_mul d.lab g, d.lab_t]
  exact mul_inv_cancel_left _ _

@[simp] theorem turn_self (ψ g : G) : d.turn ψ ψ g rfl = id := by
  ext
  simp [turn, mul_assoc]

variable [Finite L]

/-- Side label fiber. -/
def fiber (g : G) : Finset L := (Set.toFinite {l | d.base l = d.key g}).toFinset

theorem mem_fiber {l : L} {g : G} : l ∈ d.fiber g ↔ d.base l = d.key g := by
  simp [fiber]

def tagEquiv (g : G) : d.Tag ≃ d.fiber g where
  toFun i := ⟨d.lab g * i.val, by
    rw [mem_fiber, map_mul, (show d.base i.val = 1 from i.property), mul_one]; rfl⟩
  invFun l := ⟨(d.lab g)⁻¹ * l.val, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, d.mem_fiber.mp l.property]; exact inv_mul_cancel _⟩
  left_inv _ := Subtype.ext (inv_mul_cancel_left ..)
  right_inv _ := Subtype.ext (mul_inv_cancel_left ..)

theorem card_fiber (g) : (d.fiber g).card * Nat.card K = Nat.card L := by
  have h := d.base.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr d.onto] at h
  rw [Nat.card_congr (d.tagEquiv g)] at h
  simpa using h

def widthKey (s : ℝ) : Seg := ⟨-s,0⟩

abbrev Slots (R s : ℝ) := Seg.Index (widthKey s) (grid R)

/-- Horizontal span s, radius-log interval [y,y+s] (orientation indexed by slope). -/
def mesh (R s y : ℝ) (g : G) : Meshed L (Slots R s) where
  I := (widthKey s).shift (-y)
  S := d.fiber g
  cell i := i.seg.shift (-y)

variable {R s y : ℝ} {g : G}

def tag (z : (d.mesh R s y g).Vert) : d.Tag :=
  (d.tagEquiv g).symm z.2

theorem lab_tag (z : (d.mesh R s y g).Vert) :
    d.lab (g * d.t (d.tag z)) = (d.mesh R s y g).label z := by
  rw [map_mul, d.lab_t]
  exact congrArg Subtype.val ((d.tagEquiv g).apply_symm_apply z.2)

theorem good (hs : 0 < s) : (d.mesh R s y g).Good where
  pos := ((show (widthKey s).Pos from neg_neg_of_pos hs).shift _)
  labels := ⟨d.lab g, d.mem_fiber.mpr rfl⟩
  partition := (Seg.Index.partition ..).shift _


variable (R s y g)

@[simp] theorem lo : (d.mesh R s y g).I.lo = -s + -y := rfl

@[simp] theorem hi : (d.mesh R s y g).I.hi = -y := zero_add _

@[simp] theorem span : (d.mesh R s y g).I.span = s := by
  simp [Seg.span]

@[simp] theorem density : (d.mesh R s y g).density = (Nat.card K : ℝ)⁻¹ := by
  let : Finite K := Finite.of_surjective _ d.onto
  rw [Side.density, ← one_div]
  refine (div_eq_div_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')).mpr ?_
  rw [one_mul]
  exact_mod_cast d.card_fiber g

@[simp] theorem horiz : (d.mesh R s y g).horiz = s / Nat.card K := by
  simp [Side.horiz, div_eq_mul_inv]

variable {R s y g}

theorem quality (hR : 100 ≤ R) (hs : s ≤ R) :
    (d.mesh R s y g).Quality R (1/16) where
  partition := (Seg.Index.partition ..).shift _
  fine i := by
    rw [mesh, Seg.span_shift]
    refine (i.fine (R := R) (by linarith) le_rfl (by simp [widthKey]; linarith)
      (by simp [widthKey]; linarith)).trans ?_
    rw [neg_mul, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (4*R)])
  count := by
    rw [Slots, Seg.Index.card]
    exact ((count_grid (R := R) (by linarith)).cells (by linarith) _).le.trans
      (Real.exp_le_exp.mpr (by linarith))

/-- Cellwise shift compatible with tags. -/
def slide (z : (d.mesh R s y g).Vert) (σ ψ : G) (he : d.key σ = d.key ψ)
    (a : ℝ) : (d.mesh R s (y+a) (ψ*g)).Vert :=
  (z.1, d.tagEquiv _ (d.turn σ ψ g he (d.tag z)))

theorem tag_slide (z : (d.mesh R s y g).Vert) (σ ψ he a) :
    d.tag (d.slide z σ ψ he a) = d.turn σ ψ g he (d.tag z) :=
  (d.tagEquiv _).symm_apply_apply _

theorem lab_slide (z : (d.mesh R s y g).Vert) (σ ψ he a) :
    (d.mesh ..).label (d.slide z σ ψ he a) =
      d.lab σ * (d.mesh ..).label z := by
  rw [← d.lab_tag, d.tag_slide, d.lab_turn, map_mul, d.lab_tag]

theorem seg_slide (z : (d.mesh R s y g).Vert) (σ ψ he a) :
    (d.mesh ..).seg (d.slide z σ ψ he a) =
      ((d.mesh ..).seg z).shift (-a) := by
  change z.1.seg.shift (-(y+a)) = (z.1.seg.shift (-y)).shift (-a)
  ext <;> simp [Seg.shift] <;> ring


/-- Frobenius returns after its order in the coarse quotient. -/
theorem return_mem (g : G) (f l : L) :
    f ^ orderOf (d.base f) * l ∈ d.fiber g ↔ l ∈ d.fiber g := by
  simp [mem_fiber]

theorem return_not_mem {f : L} {j : ℕ} (hj : 0 < j) (hlt : j < orderOf (d.base f))
    {l : L} (hl : l ∈ d.fiber g) :
    f ^ j * l ∉ d.fiber g := by
  intro h
  rw [mem_fiber, map_mul, map_pow, d.mem_fiber.mp hl] at h
  have he : (d.base f)^j = 1 := mul_right_cancel (h.trans (one_mul _).symm)
  exact not_le_of_gt hlt (orderOf_le_of_pow_eq_one hj he)

end Deck
end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical
