module

public import OAI.NumberTheory.Langlands.SurfacePort
public import OAI.NumberTheory.Langlands.RankHom

/-!
# Scenes over passive labels

Cut-level interface to the slots, surface, lenses, etc. of P8
(§§71–74). We use **emitter** order. Length units in a scene are always
normalized: rank one unless empty (rank zero). Absolute lengths obtained
by multiplying by an area specific to an application.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

/-- A normalized ranked lattice varying functorially with a passive label. -/
structure Rack where
  rank : ℝ
  rank_spec : rank = 0 ∨ rank = 1
  Cut : Alphabet → Type
  [lattice (A) : CompleteLattice (Cut A)]
  [ranked (A) : Ranked (Cut A)]
  [ok (A) : CutOK (Cut A)]
  rk_top (A) : rk (⊤ : Cut A) = rank
  /-- Cylindrical extension and/or relabelling. -/
  push {A B} : Port A B → Cut A → Cut B
  push_refl {A} (x : Cut A) : push (.refl A) x = x
  push_trans {A B C} (f : Port A B) (g : Port B C) (x : Cut A) :
    push (f.trans g) x = push g (push f x)
  rk_push {A B} (f : Port A B) (x : Cut A) : rk (push f x) = rk x
  push_top {A B} (f : Port A B) : push f ⊤ = ⊤
  push_bot {A B} (f : Port A B) : push f ⊥ = ⊥
  push_inf {A B} (f : Port A B) (x y : Cut A) :
    push f (x ⊓ y) = push f x ⊓ push f y
  push_sup {A B} (f : Port A B) (x y : Cut A) :
    push f (x ⊔ y) = push f x ⊔ push f y

namespace Rack

attribute [instance] lattice ranked ok
attribute [simp] rk_top rk_push push_refl push_top push_bot push_inf push_sup

variable (R : Rack) {A B : Alphabet}

theorem rank_nonneg : 0 ≤ R.rank := by rcases R.rank_spec with h | h <;> simp [h]

theorem rank_le_one : R.rank ≤ 1 := by rcases R.rank_spec with h | h <;> simp [h]

theorem rk_le_rank (x : R.Cut A) : rk x ≤ R.rank :=
  (rk_mono le_top).trans_eq (R.rk_top A)

theorem rk_le_one (x : R.Cut A) : rk x ≤ 1 := (R.rk_le_rank x).trans R.rank_le_one

theorem trivial_cut (h : R.rank = 0) (x : R.Cut A) : x = ⊤ :=
  eq_of_le_of_rk_ge le_top (by rw [rk_top, h]; exact rk_nonneg _)

/-- `push` as a bundled lattice hom. -/
def pushHom (f : Port A B) : RankHom (R.Cut A) (R.Cut B) where
  toFun := R.push f
  map_inf' := R.push_inf f
  map_sup' := R.push_sup f
  map_top' := R.push_top f
  map_bot' := R.push_bot f
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' _ := by rw [one_mul]; exact R.rk_push ..

@[simp] theorem pushHom_scale (f : Port A B) : (R.pushHom f).scale = 1 := rfl

@[simp] theorem pushHom_apply (f : Port A B) (x : R.Cut A) :
    R.pushHom f x = R.push f x := rfl

@[simp] theorem push_le_push (f : Port A B) (x y : R.Cut A) :
    R.push f x ≤ R.push f y ↔ x ≤ y :=
  (R.pushHom f).le_iff_le zero_lt_one x y

theorem push_injective (f : Port A B) : Function.Injective (R.push f) :=
  (R.pushHom f).injective zero_lt_one

@[simp] theorem rdist_push (f : Port A B) (x y : R.Cut A) :
    rdist (R.push f x) (R.push f y) = rdist x y := by
  simpa using (R.pushHom f).rdist_apply x y

@[simp] theorem push_port_symm (g : A.Gate B) (x : R.Cut A) :
    R.push g.symm.port (R.push g.port x) = x := by
  rw [← push_trans, Port.port_trans_symm, push_refl]

@[simp] theorem push_symm_port (g : A.Gate B) (x : R.Cut B) :
    R.push g.port (R.push g.symm.port x) = x :=
  R.push_port_symm g.symm x

end Rack

/-- Static (passive clear) cuts. -/
structure Static extends Rack where
  rank_eq : rank = 1
  indep {A B C} {f : Port A C} {g : Port B C} (h : f.Apart g)
      (x : Cut A) (d : Cut B) : rk (push f x ⊓ push g d) = rk x * rk d

attribute [simp] Static.rank_eq

/-- A scene that can display static data, with independence on fresh factors.
No independence assumed between two *nonstatic* cuts (in a slot they may
correlate through location and depth). -/
structure Screen (S : Static) extends Rack where
  st {A} : S.Cut A → Cut A
  rk_st {A} (d : S.Cut A) : rk (st d) = rank * rk d
  st_top {A} : st (⊤ : S.Cut A) = ⊤
  st_bot {A} : st (⊥ : S.Cut A) = ⊥
  st_inf {A} (c d : S.Cut A) : st (c ⊓ d) = st c ⊓ st d
  st_sup {A} (c d : S.Cut A) : st (c ⊔ d) = st c ⊔ st d
  st_push {A B} (f : Port A B) (d : S.Cut A) : st (S.push f d) = push f (st d)
  indep {A B C} {f : Port A C} {g : Port B C} (h : f.Apart g)
      (x : Cut A) (d : S.Cut B) : rk (push f x ⊓ push g (st d)) = rk x * rk d

namespace Screen

attribute [simp] rk_st st_top st_bot st_inf st_sup

variable {S : Static} (X : Screen S)

/-- `st` as a bundled lattice hom. -/
def stHom (A : Alphabet) : RankHom (S.Cut A) (X.Cut A) where
  toFun := X.st
  map_inf' := X.st_inf
  map_sup' := X.st_sup
  map_top' := X.st_top
  map_bot' := X.st_bot
  scale := X.rank
  scale_nonneg := X.rank_nonneg
  rk_apply' := X.rk_st

@[simp] theorem stHom_scale (A : Alphabet) : (X.stHom A).scale = X.rank := rfl

@[simp] theorem stHom_apply {A : Alphabet} (d : S.Cut A) : X.stHom A d = X.st d := rfl

end Screen

/-- Static as a screen. -/
@[instance_reducible] def Static.screen (S : Static) : Screen S where
  toRack := S.toRack
  st d := d
  rk_st _ := by rw [S.rank_eq, one_mul]
  st_top := rfl
  st_bot := rfl
  st_inf _ _ := rfl
  st_sup _ _ := rfl
  st_push _ _ := rfl
  indep := S.indep

end OAI.NumberTheory.Langlands.GaloisReciprocity
