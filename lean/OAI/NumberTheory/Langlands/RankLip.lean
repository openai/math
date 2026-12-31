module

public import OAI.NumberTheory.Langlands.RankHom

/-!
# Monotone maps with an upper bound on rank stretch

As `RankMono`, but need not scale lengths exactly. E.g. passage to one graded
piece; lens restrictions with nonuniform marginals in P8.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Upper bound on stretching rank increments. -/
def RankBound {L M : Type*} [Lattice L] [Ranked L] [Lattice M] [Ranked M]
    (f : L → M) (c : ℝ) : Prop :=
  ∀ ⦃x y⦄, x ≤ y → rk (f y) - rk (f x) ≤ c * (rk y - rk x)

/-- A Lipschitz monotone map preserving both bounds. -/
structure RankLip (L M : Type*)
    [Lattice L] [BoundedOrder L] [Ranked L] [Lattice M] [BoundedOrder M] [Ranked M] where
  toFun : L → M
  monotone : Monotone toFun
  map_bot : toFun ⊥ = ⊥
  map_top : toFun ⊤ = ⊤
  bound : ∃ c, 0 ≤ c ∧ RankBound toFun c

namespace RankLip

variable {L M N : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice M] [BoundedOrder M] [Ranked M] [Lattice N] [BoundedOrder N] [Ranked N]
  (f : RankLip L M)

instance : CoeFun (RankLip L M) (fun _ => L → M) := ⟨toFun⟩
attribute [coe] toFun
attribute [simp] map_top map_bot

@[ext] theorem ext {f g : RankLip L M} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; cases funext h; rfl

/-- Composing on the right with `f` gives a valuation for rank.
Not automatic for individual pieces of a grading. -/
def Mod : Prop :=
  ∀ x y, rk (f (x ⊔ y)) + rk (f (x ⊓ y)) = rk (f x) + rk (f y)

/-- Both joins and meets preserved (stronger than `Mod`). -/
structure Exact : Prop where
  inf (x y) : f (x ⊓ y) = f x ⊓ f y
  sup (x y) : f (x ⊔ y) = f x ⊔ f y

theorem Exact.mod {f : RankLip L M} (h : f.Exact) : f.Mod :=
  fun x y => by rw [h.inf, h.sup, rk_sup_add_rk_inf]

theorem map_inf_le (x y : L) : f (x ⊓ y) ≤ f x ⊓ f y :=
  le_inf (f.monotone inf_le_left) (f.monotone inf_le_right)

theorem sup_le_map (x y : L) : f x ⊔ f y ≤ f (x ⊔ y) :=
  sup_le (f.monotone le_sup_left) (f.monotone le_sup_right)

/-- Intersection gain. -/
def gain (x y : L) : ℝ :=
  rk (f x ⊓ f y) - rk (f (x ⊓ y))

theorem gain_nonneg (x y : L) : 0 ≤ f.gain x y :=
  sub_nonneg.mpr (rk_mono (f.map_inf_le x y))

theorem gap_le {c : ℝ} (h : RankBound f c) (x y : L) :
    gap (f x) (f y) ≤ c * gap x y :=
  (sub_le_sub_left (rk_mono (f.map_inf_le x y)) _).trans (h inf_le_left)

theorem rdist_le {c : ℝ} (h : RankBound f c) (x y : L) :
    rdist (f x) (f y) ≤ c * rdist x y := by
  rw [rdist, rdist, mul_add]
  exact add_le_add (f.gap_le h x y) (f.gap_le h y x)

def comp (g : RankLip M N) (f : RankLip L M) : RankLip L N where
  toFun x := g (f x)
  monotone := g.monotone.comp f.monotone
  map_bot := by rw [map_bot, map_bot]
  map_top := by rw [map_top, map_top]
  bound := by
    obtain ⟨c, hc, hc'⟩ := f.bound
    obtain ⟨d, hd, hd'⟩ := g.bound
    refine ⟨d * c, mul_nonneg hd hc, ?_⟩
    intro x y h
    rw [mul_assoc]
    exact (hd' (f.monotone h)).trans (mul_le_mul_of_nonneg_left (hc' h) hd)

@[simp] theorem comp_apply (g : RankLip M N) (f : RankLip L M) (x : L) :
    g.comp f x = g (f x) := rfl

/-- Every RankHom gives a RankLip. -/
def _root_.OAI.NumberTheory.Langlands.RankHom.toRankLip (f : RankHom L M) : RankLip L M where
  toFun := f
  monotone := f.monotone
  map_bot := f.map_bot'
  map_top := f.map_top'
  bound := ⟨_, f.scale_nonneg, fun {x y} _ => by
    rw [f.rk_apply, f.rk_apply, mul_sub]⟩

@[simp] theorem _root_.OAI.NumberTheory.Langlands.RankHom.toRankLip_apply (f : RankHom L M) (x : L) :
    f.toRankLip x = f x := rfl

variable (L) in
def id : RankLip L L := (RankHom.id L).toRankLip

@[simp] theorem id_apply (x : L) : id L x = x := rfl

end RankLip

end OAI.NumberTheory.Langlands
