module

public import OAI.NumberTheory.Langlands.RankedBasic

/-!
# Grading-type maps

A bundled monotone map preserving endpoints of bounded lattices and scaling the rank.
Unlike `RankHom`, this needn't respect meets or joins. The main example is sending a
subobject to its associated graded (Paper 7 `lem:grade`). These maps push flags forward,
contracting their metric (after scaling) since upper tails can only increase.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Monotone rank-scaling map preserving endpoints, as for grading.

Not `FunLike`: when the ranking is zero, the scale is extra data.
-/
structure RankMono (L M : Type*) [Lattice L] [BoundedOrder L] [Ranked L]
    [Lattice M] [BoundedOrder M] [Ranked M] where
  toFun : L → M
  monotone : Monotone toFun
  map_top : toFun ⊤ = ⊤
  map_bot : toFun ⊥ = ⊥
  scale : ℝ
  scale_nonneg : 0 ≤ scale
  rk_apply (x : L) : rk (toFun x) = scale * rk x

namespace RankMono

variable {L M N : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice M] [BoundedOrder M] [Ranked M]
  [Lattice N] [BoundedOrder N] [Ranked N]

instance : CoeFun (RankMono L M) (fun _ => L → M) := ⟨toFun⟩

attribute [simp] map_top map_bot rk_apply

@[ext]
theorem ext {f g : RankMono L M} (scale : f.scale = g.scale) (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g
  congr
  exact funext h

variable (L) in
/-- Identity grading. -/
def id : RankMono L L where
  toFun := _root_.id
  monotone := monotone_id
  map_top := rfl
  map_bot := rfl
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply _ := (one_mul _).symm

@[simp] theorem id_apply (x : L) : id L x = x := rfl

@[simp] theorem id_scale : (id L).scale = 1 := rfl

/-- Composite grading. -/
def comp (g : RankMono M N) (f : RankMono L M) : RankMono L N where
  toFun x := g (f x)
  monotone := g.monotone.comp f.monotone
  map_top := by rw [map_top, map_top]
  map_bot := by rw [map_bot, map_bot]
  scale := g.scale * f.scale
  scale_nonneg := mul_nonneg g.scale_nonneg f.scale_nonneg
  rk_apply x := by rw [rk_apply, rk_apply, mul_assoc]

variable (f : RankMono L M)

@[simp] theorem comp_apply (g : RankMono M N) (x : L) : g.comp f x = g (f x) := rfl

@[simp] theorem comp_scale (g : RankMono M N) : (g.comp f).scale = g.scale * f.scale := rfl

@[simp] theorem comp_id : f.comp (id L) = f :=
  ext (mul_one _) fun _ => rfl

@[simp] theorem id_comp : (id M).comp f = f :=
  ext (one_mul _) fun _ => rfl

theorem comp_assoc {P : Type*} [Lattice P] [BoundedOrder P] [Ranked P]
    (g : RankMono M N) (h : RankMono N P) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext (mul_assoc ..) fun _ => rfl

theorem gap_le (x y : L) : gap (f x) (f y) ≤ f.scale * gap x y := by
  rw [gap, gap, mul_sub, ← f.rk_apply, ← f.rk_apply]
  exact sub_le_sub_left (rk_mono (le_inf (f.monotone inf_le_left)
    (f.monotone inf_le_right))) _

theorem rdist_le (x y : L) : rdist (f x) (f y) ≤ f.scale * rdist x y := by
  rw [rdist, rdist, mul_add]
  exact add_le_add (f.gap_le ..) (f.gap_le ..)

end RankMono

end OAI.NumberTheory.Langlands
