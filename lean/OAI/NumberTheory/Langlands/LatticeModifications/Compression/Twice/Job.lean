module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.TwiceAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.BoxBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Budget

/-!
# Two resolutions: static data and rectangular scales
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice

open EN

variable {ι B : Type} [Fintype ι] {d : Budget} {F C : Lab finiteKit}

/-- Constant along all axes. -/
abbrev cube (ι : Type) (r : ℝ) : V ι := fun _ => r

/-- A strip from grid spacing x to side y, with an integral number of ticks. -/
structure Strip (x y : ℝ) where
  count : ℕ+
  pos : 0 < x
  scale : count.val * x = y

namespace Strip

variable {x y z : ℝ} (s : Strip x y)

include s
lemma limit : x ≤ y := by
  rw [← s.scale]; exact le_mul_of_one_le_left s.pos.le (by exact_mod_cast s.count.pos)

lemma upper : 0 < y := s.pos.trans_le s.limit

lemma tick : y ∈ ticks x := s.scale ▸ nat_mul_tick ..

lemma jump {ε} (h : x ≤ ε * y) : 1 ≤ ε * s.count.val := by
  apply le_of_mul_le_mul_right _ s.pos
  rwa [one_mul, mul_assoc, s.scale]

def trans (t : Strip y z) : Strip x z :=
  ⟨t.count * s.count, s.pos, by rw [PNat.mul_coe, Nat.cast_mul, mul_assoc, s.scale, t.scale]⟩

lemma count_trans (t : Strip y z) (u : Strip x z) :
    t.count.val * s.count.val = u.count.val :=
  Nat.cast_inj (R := ℝ) |>.mp
    (mul_right_cancel₀ s.pos.ne' (by rw [Nat.cast_mul, mul_assoc, s.scale, t.scale, u.scale]))

abbrev index (s : Strip x y) (ι : Type) [Fintype ι] : Lab finiteKit :=
  Lab.ofFinite (ι → Fin s.count.val)

def atV (i : s.index ι) : V ι := fun j => (i j).val * x

lemma grid (i : s.index ι) (j : ι) : s.atV i j ∈ ticks x := nat_mul_tick ..

lemma bound (i : s.index ι) : ‖s.atV i‖ ≤ y := by
  rw [pi_norm_le_iff_of_nonneg s.upper.le]
  intro j
  have := s.pos
  rw [atV, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (i j).isLt.le) s.pos.le).trans s.scale.le

section
variable (t : Strip y z) (u : Strip x z)

def join : Lab.Gate ((t.index ι).prod (s.index ι)) (u.index ι) where
  toEquiv :=
    let e := finProdFinEquiv.trans (finCongr (s.count_trans t u))
    { toFun := fun (i, k) j => e (i j, k j)
      invFun := fun f => (fun j => (e.symm (f j)).1, fun j => (e.symm (f j)).2)
      left_inv := by intro ⟨i, k⟩; simp
      right_inv := by intro f; simp }
  isMap' := trivial

lemma join_at (i : t.index ι) (k : s.index ι) :
    u.atV (s.join t u (i, k)) = t.atV i + s.atV k := by
  funext j

  change (↑((k j).val + s.count.val * (i j).val) : ℝ) * x = (i j).val * y + (k j).val * x
  rw [Nat.cast_add, Nat.cast_mul, add_mul, mul_comm (s.count.val : ℝ), mul_assoc, s.scale, add_comm]

end

omit s
def get (n : ℕ) (hp : 0 < x) (hq : 0 < y) (he : n * x = y) : Strip x y :=
  ⟨⟨n, Nat.cast_pos (α := ℝ) |>.mp (pos_of_mul_pos_left (he.symm ▸ hq) hp.le)⟩, hp, he⟩

end Strip

structure Slice (c : Cell) (x σ y : ℝ) : Prop where
  pos : 0 < σ
  mesh : c.mesh σ = x
  side : c.side σ = y

namespace Slice

variable {c : Cell} {x σ y : ℝ} (s : Slice c x σ y)

def depth : Strip x σ :=
  ⟨c.depth, s.mesh ▸ c.mesh_pos s.pos, by rw [← s.mesh, Cell.mesh, mul_div_cancel₀]; positivity⟩

def width : Strip σ y := ⟨c.bins, s.pos, s.side⟩

def strip : Strip x y := s.depth.trans s.width

lemma point (i : (box ι c).Noise) :
    (box ι c).point (cube ι σ) i = s.strip.atV i := by
  funext j
  change _ * c.mesh σ = _
  rw [s.mesh]
  rfl

omit [Fintype ι] in
include s in
lemma good {ε} (hd : x ≤ ε * σ) (hw : σ ≤ ε * y) : (box ι c).Good ε :=
  fun _ => ⟨s.width.jump hw, s.depth.jump hd⟩

end Slice

abbrev Strip.cell {x σ y} (d : Strip x σ) (w : Strip σ y) : Cell := ⟨w.count, d.count⟩

lemma Strip.slice {x σ y} (d : Strip x σ) (w : Strip σ y) :
    Slice (d.cell w) x σ y :=
  ⟨w.pos, (div_eq_iff (by change (d.count.val : ℝ) ≠ 0; positivity)).mpr
    (d.scale.symm.trans (mul_comm ..)), w.scale⟩

structure Job (ι B : Type) [Fintype ι] (d : Budget) (F C : Lab finiteKit) where
  f : Msg ι B F
  c : Msg ι B C
  aux : Cell
  rest : Cell
  P : Lab finiteKit
  W : Width ι
  R : ℝ
  b : ℝ
  σ : ℝ
  τ : ℝ
  σ₀ : ℝ
  g : ℝ
  n : ℕ
  setup : Setup d.L d.ε f c aux rest P W R b σ τ σ₀ g n

namespace Job

variable (s : Job ι B d F C)

lemma g_pos : 0 < s.g := s.setup.pos
lemma σ₀_pos : 0 < s.σ₀ := pos_of_mul_pos_right (s.g_pos.trans_le s.setup.g_le) d.positive.le
lemma τ_pos : 0 < s.τ := pos_of_mul_pos_right (s.σ₀_pos.trans_le s.setup.fine_le) d.positive.le
lemma σ_pos : 0 < s.σ := pos_of_mul_pos_right (s.τ_pos.trans_le s.setup.mesh_le) d.positive.le
lemma b_pos : 0 < s.b := pos_of_mul_pos_right (s.σ_pos.trans_le s.setup.coarse_le) d.positive.le
lemma R_pos : 0 < s.R := pos_of_mul_pos_right (s.b_pos.trans_le s.setup.side_le) d.positive.le

lemma auxSlice : Slice s.aux s.τ s.σ s.b :=
  ⟨s.σ_pos, s.setup.coarse_mesh, s.setup.coarse_side⟩

lemma restSlice : Slice s.rest s.g s.σ₀ s.b :=
  ⟨s.σ₀_pos, s.setup.fine_mesh, s.setup.fine_side⟩

def jump : Strip s.σ₀ s.τ :=
  Strip.get _ s.σ₀_pos s.τ_pos ((mul_comm ..).trans s.setup.dvd.choose_spec.symm)

def residue : Strip s.g s.τ :=
  Strip.get _ s.g_pos s.τ_pos ((mul_comm ..).trans s.setup.scale.symm)

abbrev Z := box ι s.aux
abbrev Rst := box ι s.rest
abbrev Guest := C.prod (s.Rst.noise.lab.prod s.P)
abbrev J := s.residue.index ι

def refine : Lab.Gate (s.Z.noise.lab.prod s.J) s.Rst.noise.lab :=
  s.residue.join s.auxSlice.strip s.restSlice.strip

lemma fine_small : s.σ₀ ≤ d.ε * s.b :=
  (s.jump.limit.trans s.auxSlice.depth.limit).trans s.setup.coarse_le

lemma rest_good : s.Rst.Good d.ε :=
  s.restSlice.good s.setup.g_le s.fine_small

lemma aux_good : s.Z.Good d.ε :=
  s.auxSlice.good s.setup.mesh_le s.setup.coarse_le

end Job

end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice
