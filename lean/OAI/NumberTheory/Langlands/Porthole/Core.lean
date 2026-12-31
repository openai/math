module

public import OAI.NumberTheory.Langlands.TensorPP.PPActive
public import OAI.NumberTheory.Langlands.OfCategoryRank
public import OAI.NumberTheory.Langlands.Spec
public import OAI.NumberTheory.Langlands.TensorPP.PPPull

/-!
# Viewing wires in a heart

Given an additive functor `F` from wires to an abelian category with length,
we can form `F.pp`, the predicate system of subobjects at all wires.
`Porthole F` is what it takes to make this a wire system after normalizing length.
We include this factor (`W`) as data so for instance when changing wires
by a tensor functor, normalization stays put.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
universe u

variable {K C : Ac.{u}} [Tensor K] [Abel C] [Measured C]

/-- Cylinders, coherent for the length normalization where the unit has rank 1. -/
structure Porthole (F : AF K C) where
  ten : TensorPP F.pp.toRawPP
  W : ℝ
  pos : 0 < W
  unit : len C (F (tUnit K)) = W
  sz {X} (s : Sb (F X)) (Y : K) :
    (len C).sb (ten.cylSb Y s) = (len C).sb s * (len C (F Y) / W)

namespace Porthole

variable {F : AF K C} (p : Porthole F)

abbrev cyl (Y : K) {X} (s : Sb (F X)) : Sb (F (X ⊗ₒ Y)) :=
  p.ten.cylSb Y s

abbrev active : Active F := p.ten.active

def rank (X : K) : ℝ := len C (F X) / p.W

theorem len_val (X : K) : len C (F X) = p.W * p.rank X :=
  (mul_div_cancel₀ _ p.pos.ne').symm

/-- View with length normalized. -/
@[instance_reducible] def sys : WireSys K where
  toPP := F.pp
  len := {
    val := fun {X} (s : Sb (F X)) => (len C).sb s / p.W
    bot := by
      intro X
      change (len C).sb (⊥ : Sb (F X)) / p.W = _
      rw [Length.sb_bot, zero_div]
    add := by
      intro X Y f s
      rw [← add_div]
      exact congrArg (· / p.W) ((len C).toPP.add (F.map f) s)
  }
  strict _ _ _ h := (div_lt_div_iff_of_pos_right p.pos).mpr
    ((len_faithful C).sb_strictMono _ h)
  ten := p.ten
  len_unit := by
    change (len C).sb (⊤ : Sb (F (tUnit K))) / p.W = _
    rw [Length.sb_top, p.unit, div_self p.pos.ne']
  len_cyl Y X s := by
    change (len C).sb (p.ten.cylSb Y s) / p.W =
      (len C).sb s / p.W * ((len C).sb (⊤ : Sb (F Y)) / p.W)
    rw [p.sz, Length.sb_top]
    exact mul_div_right_comm ..

/-- Cut as predicate. -/
def tag {X : K} (s : Sb (F X)) : p.sys.pred X := s

theorem rk_tag {X : K} (s : Sb (F X)) : rk (p.tag s) = (len C).sb s / p.W := rfl

theorem mass_eq (X : K) : p.sys.mass X = p.rank X := by
  change (len C).sb (⊤ : Sb (F X)) / p.W = _
  rw [Length.sb_top]
  rfl

@[simp] theorem rank_unit : p.rank (tUnit K) = 1 := (p.mass_eq _).symm.trans p.sys.mass_unit

@[simp] theorem rank_tensor (X Y : K) :
    p.rank (X ⊗ₒ Y) = p.rank X * p.rank Y := by rw [← mass_eq, ← mass_eq, ← mass_eq, WireSys.mass_tensor]

theorem rk_wr {X Y : K} (f : Mor (F X) (F Y)) (Z : K) :
    (len C).rk (p.active.wr f Z) = (len C).rk f * p.rank Z := by
  rw [Length.rk, Length.rk, ← Mor.push_top, ← @Mor.push_top _ _ _ _ f]
  have e : p.ten.cylSb Z (⊤ : Sb (F X)) = ⊤ := p.ten.cyl_top _
  change (len C).sb ((p.ten.active.wr f Z).push ⊤) = _
  rw [← e, ← p.ten.cyl_push, p.sz]
  rfl

variable {D : Ac.{u}} [Abel D] [Measured D] {G : AF K D} (q : Porthole G)

abbrev Spec := p.sys.Spec q.sys

abbrev Emb := p.sys.Emb q.sys

variable {p q}

namespace Spec

variable (s : p.Spec q) {X Y : K}

/-- Specializing a cut. -/
def sb (c : Sb (F X)) : Sb (G X) := s.sp (p.tag c)

theorem size (c : Sb (F X)) :
    (len D).sb (s.sb c) / q.W = (len C).sb c / p.W := s.rk_sp _

theorem cyl (c : Sb (F X)) (Y : K) :
    s.sb (p.cyl Y c) = q.cyl Y (s.sb c) := s.sp_cyl _ _

include s in
theorem rank_eq (X : K) : p.rank X = q.rank X := by
  rw [← mass_eq, ← mass_eq]
  exact ((congrArg rk s.sp_top).symm.trans (s.rk_sp _)).symm

/-- Un-normalized observation (compare `Spec.obs`, rank normalization). -/
def watch : Obs F.rankPP G.rankPP where
  toSpMap := s.toSpMap
  scale := q.W / p.W
  nonneg := div_nonneg q.pos.le p.pos.le
  len c := by
    change (len D).sb (s.sb c) = q.W / p.W * (len C).sb c
    calc
      _ = q.W * ((len C).sb c / p.W) := by rw [← s.size c, mul_div_cancel₀ _ q.pos.ne']
      _ = _ := by rw [← mul_div_assoc, mul_div_right_comm]

end Spec

namespace Emb

variable (s : p.Emb q) {X Y : K}

/-- As specialization (wrapper for `WireSys.Emb.spec`). -/
def asSpec : p.Spec q := s.spec

/-- Image of a cut. -/
def sb (c : Sb (F X)) : Sb (G X) := s (p.tag c)

/-- Action on wire arrows. -/
def map (f : Mor (F X) (F Y)) : Mor (G X) (G Y) :=
  (show F.pp.Hom G.pp from s.toHom).mapWire f

theorem cyl (c : Sb (F X)) (Y : K) :
    s.sb (p.cyl Y c) = q.cyl Y (s.sb c) := s.app_cyl _ _

abbrev hom : F.pp.Hom G.pp := s.toHom

theorem graph (f : Mor (F X) (F Y)) : s.sb (F.graphSb f) = G.graphSb (s.map f) :=
  s.hom.wireSb_graph _

theorem sb_le_sb {a b : Sb (F X)} : s.sb a ≤ s.sb b ↔ a ≤ b := s.app_le_app

theorem push (f : Mor (F X) (F Y)) (c : Sb (F X)) :
    s.sb (f.push c) = (s.map f).push (s.sb c) := s.hom.wireSb_push _ _

theorem pull (f : Mor (F X) (F Y)) (c : Sb (F Y)) :
    s.sb (f.pull c) = (s.map f).pull (s.sb c) := s.hom.wireSb_pull _ _

theorem map_map (f : Mor X Y) : s.map (F.map f) = G.map f := s.hom.mapWire_map _

theorem map_seq {Z} (f : Mor (F X) (F Y)) (g : Mor (F Y) (F Z)) :
    s.map (f ≫ₐ g) = s.map f ≫ₐ s.map g := s.hom.mapWire_seq _ _

theorem map_wr (f : Mor (F X) (F Y)) (Z : K) :
    s.map (p.active.wr f Z) = q.active.wr (s.map f) Z := by
  have h := s.cyl (F.graphSb f) Z
  unfold Porthole.cyl at h
  rw [graph, TensorPP.cyl_graph, TensorPP.cyl_graph] at h
  exact ((tRight Z).seq G).graphSb_le_graphSb.mp
    (((s.hom.wireSb_graph_seq _ _).symm.trans h).le)

end Emb

variable (p) {L : Ac.{u}} [Tensor L]

/-- Changing the wires. -/
@[instance_reducible] def pull (T : TFun L K) : Porthole (T.toAF.seq F) where
  ten := p.ten.pull T
  W := p.W
  pos := p.pos
  unit := (Length.iso (len C) (F.iso T.unit).symm).trans p.unit
  sz {X} _ Y :=
    ((len C).sb_push_monic (F.iso (T.mul X Y)).hom_monic _).trans (p.sz _ _)

theorem pull_cyl (T : TFun L K) {X : L} (Y : L) (c : Sb (F (T X))) :
    (p.pull T).cyl Y c = (F.map (T.mul X Y).hom).push (p.cyl (T Y) c) := rfl

theorem pull_wr (T : TFun L K) {X Y : L} (f : Mor (F (T X)) (F (T Y))) (Z : L) :
    p.active.wr f (T Z) ≫ₐ F.map (T.mul Y Z).hom =
      F.map (T.mul X Z).hom ≫ₐ (p.pull T).active.wr f Z := by
  let l := T.toAF.seq ((tRight (T Z)).seq F)
  let r := (tRight Z).seq (T.toAF.seq F)
  let t : AT l r :=
    ⟨fun X => F.map (T.mul X Z).hom, by
      intro X Y f
      change F.map (T.map f ▷ₐ T Z) ≫ₐ _ = _ ≫ₐ F.map (T.map _)
      rw [← F.map_seq, ← F.map_seq]
      exact congrArg F.map (by simpa using! T.mul_nat f (aid Z))⟩
  apply t.natural_of_graph
  change (F.map _).push (l.graphSb _) ≤ r.graphSb _
  have h : p.cyl (T Z) ((T.toAF.seq F).graphSb f) = l.graphSb (p.active.wr f (T Z)) :=
    (p.ten.cylWireHom (T Z)).wireSb_graph_seq T.toAF f
  rw [← h]
  exact ((p.pull T).ten.cyl_graph f Z).le

end Porthole
end OAI.NumberTheory.Langlands
