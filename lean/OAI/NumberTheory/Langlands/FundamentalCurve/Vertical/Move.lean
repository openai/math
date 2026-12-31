module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Label
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-!
# Reindexing, horizontal motions and vertical motion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} {T : Tower B} {I J K : Type} {x : I} {y : J} {z : K}

/-- Coordinate changes. `shift` before reindexing, acting on the right. -/
@[ext] structure Move (T : Tower B) (x : I) (y : J) where
  f : I ↪ J
  maps : f x = y
  shift : I → T.Z

namespace Move

variable (m : Move T x y) (n : Move T y z)

def motion (g : I → T.Z) : Move T x x := ⟨.refl _, rfl, g⟩

def id : Move T x x := motion 1

def seq : Move T x z where
  f := m.f.trans n.f
  maps := show n.f (m.f x) = _ by rw [m.maps, n.maps]
  shift i := m.shift i * n.shift (m.f i)

/-- Scale by vertical motion. -/
def factor : ℝ := scale (m.shift x)

/-- Reindexing the diagonals. -/
def diag : {i // i ≠ x} ↪ {j // j ≠ y} where
  toFun i := ⟨m.f i, fun h => i.2 (m.f.injective (h.trans m.maps.symm))⟩
  inj' _ _ h := Subtype.ext <| m.f.injective (congrArg Subtype.val h)

variable (p : Pattern T x)

def val (i : {i // i ≠ x}) (a : T.Z) :=
  m.factor * p.val i (m.shift x * a * (m.shift i)⁻¹)


/-- The induced map on patterns (`fc:axes:translate`). -/
def pat : Pattern T y where
  val := Function.extend m.diag (m.val p) 0
  good j := by
    by_cases h : j ∈ Set.range m.diag
    · obtain ⟨i,rfl⟩ := h
      rw [m.diag.injective.extend_apply]
      exact ((p.good i).comp_homeomorph ((Homeomorph.mulLeft (m.shift x)).trans
        (Homeomorph.mulRight (m.shift i)⁻¹))).const_smul m.factor
    rw [Function.extend_apply' _ _ _ h]
    exact .zero

theorem pat_diag (i a) :
    (m.pat p).val (m.diag i) a = m.factor * p.val i (m.shift x * a * (m.shift i)⁻¹) := by
  unfold pat
  simp [m.diag.injective.extend_apply, val]

theorem pat_off {j} (hj : j ∉ Set.range m.diag) :
    (m.pat p).val j = 0 := Function.extend_apply' _ _ _ hj

theorem pat_mono : Monotone m.pat := by
  intro p q hp j a
  by_cases h : j ∈ Set.range m.diag
  · obtain ⟨i,rfl⟩ := h
    rw [pat_diag, pat_diag]
    exact mul_le_mul_of_nonneg_left (hp _ _) (scale_pos _).le
  rw [m.pat_off _ h, m.pat_off _ h]

@[simp] theorem pat_zero : m.pat 0 = 0 := by
  ext j a
  by_cases h : j ∈ Set.range m.diag
  · obtain ⟨i,rfl⟩ := h
    simp [pat_diag]
  rw [m.pat_off _ h]
  rfl


theorem pat_add (q : Pattern T x) : m.pat (p+q) = m.pat p + m.pat q := by
  ext j a
  by_cases h : j ∈ Set.range m.diag
  · obtain ⟨i,rfl⟩ := h
    simp [pat_diag, mul_add]
  simp [m.pat_off _ h]

@[simp] theorem pat_id : id.pat p = p := by
  ext i a
  change (id.pat p).val ((id (T := T)).diag i) a = _
  rw [pat_diag]
  simp [id, motion, factor]

set_option backward.isDefEq.respectTransparency.types false in
theorem pat_seq : (m.seq n).pat p = n.pat (m.pat p) := by
  ext k a
  by_cases hk : k ∈ Set.range n.diag
  · obtain ⟨j, rfl⟩ := hk
    rw [pat_diag]
    by_cases hj : j ∈ Set.range m.diag
    · obtain ⟨i,rfl⟩ := hj
      rw [pat_diag, show n.diag (m.diag i) = (m.seq n).diag i from rfl, pat_diag]
      simp [seq, factor, diag, scale_mul, mul_assoc, m.maps]
      rw [mul_left_comm]
    rw [m.pat_off _ hj, (m.seq n).pat_off]
    · simp
    · rintro ⟨i,e⟩
      exact hj ⟨i,n.diag.injective e⟩
  rw [n.pat_off _ hk, (m.seq n).pat_off]
  rintro ⟨i,rfl⟩
  exact hk ⟨m.diag i,rfl⟩

theorem pat_at {L : T.Level} (h : p.At L) : (m.pat p).At L := by
  intro j a b e
  by_cases hj : j ∈ Set.range m.diag
  · obtain ⟨i,rfl⟩ := hj
    rw [pat_diag, pat_diag, h i _ (_ * b * _)]
    simp [map_mul,e]
  rw [m.pat_off _ hj]
  rfl


/-- Lift along a permitted level/mode change. -/
def label {L M : T.Level} {a b : Mode} (hl : L ≤ M) (ha : a ≤ b) (i : Label x L a) :
    Label y M b where
  pat := m.pat i.pat
  at_level := (m.pat_at _ i.at_level).mono hl
  bare h := by rw [i.bare (ha.1 h), pat_zero]
  negative h := (m.pat_mono (i.negative (mt ha.2 h))).trans_eq m.pat_zero

end Move
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
