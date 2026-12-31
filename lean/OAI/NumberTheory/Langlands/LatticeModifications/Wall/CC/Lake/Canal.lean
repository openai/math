module

public import OAI.NumberTheory.Langlands.AG.AbsBox
public import OAI.NumberTheory.Langlands.AG.ChowFlat
import OAI.NumberTheory.Langlands.AG.BEquiv.EquivComp

/-!
# Transport of absolute orientations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake

open CategoryTheory AG Space

variable {k : Type} [Field k] {U V W X Y : Space k}

abbrev st (f : X ⟶ Y) (V : Space k) := prod.map f (𝟙 V)
abbrev nd (V : Space k) (f : X ⟶ Y) := prod.map (𝟙 V) f

lemma st_cart (f : X ⟶ Y) (V : Space k) : IsPullback prod.fst (st f V) f prod.fst :=
  rect_factor (prod.isPullback ..) (prod.isPullback ..) rfl rfl
lemma nd_cart (V : Space k) (f : X ⟶ Y) : IsPullback prod.snd (nd V f) f prod.snd :=
  rect_factor (prod.isPullback ..).flip (prod.isPullback ..).flip rfl rfl

variable [ChowBM k] [Biv (Space k)]

abbrev basin (x : AbsOp X) (y : AbsOp Y) : AbsOp (X ×ₛ Y) :=
  boxOp (prod.isPullback ..) x y

lemma basin_right (v : AbsOp V) (y : AbsOp Y) {f : X ⟶ Y} (α : Op f)
    (rv : BRep (toPt V)) (ry : BRep (toPt Y)) (rf : BRep f) :
    basin v (y.chain α) = (basin v y).chain (α.base (nd_cart V f)) := by
  unfold basin
  rw [← boxOp_flip _ _ _ rv (rf.comp ry), ← boxOp_flip _ _ _ rv ry]
  exact boxOp_left (h := nd V f) (prod.isPullback ..).flip (prod.isPullback ..).flip _ _ ry rv _ rf rfl rfl

omit [Biv (Space k)] in
lemma prod_rep (rx : BRep (toPt X)) (ry : BRep (toPt Y)) :
    BRep (toPt (X ×ₛ Y)) :=
  (ry.base (prod.isPullback ..).flip).comp rx

variable [Orientation k]

structure Canal (x : AbsOp X) (y : AbsOp Y) (f : X ⟶ Y) : Prop where
  target : BRep (toPt Y)
  flat : BFlat f 0
  chain : y.chain (flatOp f) = x

variable [FlatBasic k] {x : AbsOp X} {y : AbsOp Y} {f : X ⟶ Y}

lemma Canal.push (c : Canal x y f) {a : V ⟶ X} {b : V ⟶ Y} (ha : BFlat a 0)
    (e : a ≫ f = b) :
    y.chain (flatOp b) = x.chain (flatOp a) := by
  rw [← c.chain,Op.chain_assoc _ _ _ c.target c.flat.rep ha.rep e,
    flatOp_thenAs c.flat ha]

lemma Canal.trans (c : Canal x y f) {g : Y ⟶ V} {v} (d : Canal y v g) :
    Canal x v (f ≫ g) :=
  ⟨d.target,c.flat.comp d.flat,(d.push c.flat rfl).trans c.chain⟩

lemma Canal.right (c : Canal x y f) (v : AbsOp V) (rv : BRep (toPt V)) :
    Canal (basin v x) (basin v y) (nd V f) :=
  ⟨prod_rep rv c.target,c.flat.base (nd_cart ..),by
    rw [← c.chain,basin_right _ _ _ rv c.target c.flat.rep,flatOp_base c.flat]⟩

lemma Canal.left (c : Canal x y f) (v : AbsOp V) (rv : BRep (toPt V)) :
    Canal (basin x v) (basin y v) (st f V) :=
  ⟨prod_rep c.target rv,c.flat.base (st_cart ..),by
    unfold basin
    rw [← c.chain,boxOp_left (h := st f V) (prod.isPullback ..) (prod.isPullback ..) _ _ c.target rv _
      c.flat.rep rfl rfl,flatOp_base c.flat]⟩

lemma Canal.over (u : U ⟶ U) (v : V ⟶ V) [IsIso u] [IsIso v] {y : AbsOp V}
    (c : Canal y y v) {f : U ⟶ V} (hf : BEquiv f) (e : u ≫ f = f ≫ v) :
    Canal (y.chain hf.op) (y.chain hf.op) u := by
  refine ⟨hf.proper.rep.comp c.target, (BSmooth.iso u).flat, ?_⟩
  have hv : y.chain (BEquiv.iso v).op = y := (flatOp_iso v ▸ c.chain)
  rw [flatOp_iso, Op.chain_assoc _ _ _ c.target hf.proper.rep (.iso u) e,
    hf.then_equiv _ (hf.comp (BEquiv.iso v)),
    ← (BEquiv.iso v).then_equiv hf _ rfl,
    ← Op.chain_assoc _ _ _ c.target (.iso v) hf.proper.rep,hv]

lemma Canal.fiber (v : AbsOp V) (rv : BRep (toPt V))
    (u : V ×ₛ X ⟶ V ×ₛ X) (g : V ×ₛ Y ⟶ V ×ₛ Y) [IsIso u] [IsIso g]
    (hf : BEquiv f) {d} (hy : BFlat (toPt Y) d)
    (base : g ≫ prod.fst = prod.fst)
    (e : u ≫ nd V f = nd V f ≫ g) :
    Canal (basin v ((flatOp _).chain hf.op)) (basin v ((flatOp _).chain hf.op)) u := by
  rw [basin_right _ _ _ rv hy.rep hf.proper.rep,hf.op_base]
  refine Canal.over u g ⟨prod_rep rv hy.rep,(BSmooth.iso g).flat,?_⟩ _ e
  unfold basin boxOp
  have h := hy.base (prod.isPullback V Y).flip
  rw [flatOp_base hy,Op.chain_assoc _ _ _ rv h.rep (.iso g) base,
    flatOp_thenAs h (BSmooth.iso _).flat]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake
