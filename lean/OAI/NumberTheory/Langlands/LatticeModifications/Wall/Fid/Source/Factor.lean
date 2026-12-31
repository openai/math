module

public import OAI.NumberTheory.Langlands.AG.AbsBox
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.QPFlat
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.ChowPoint

/-!
# Oriented opens with specified embedding into a perfected ambient

Compatibility of the specified orientation with products.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source

open AG Space _root_.CategoryTheory

section

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [FlatBasic k] {U V X Y Z : Space k} {u : Z ⟶ U} {v : Z ⟶ V}

omit [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k] in
/-- A product map with one factor fixed is a base change. -/
lemma leg (s : Rect u v) (f : U ⟶ X) :
    IsPullback u (prod.lift (u ≫ f) v) f prod.fst :=
  rect_factor (prod.isPullback ..) s rfl rfl

lemma box_maps {f : U ⟶ X} {g : V ⟶ Y} (s : Rect u v) {d e}
    (hf : BFlat f d) (hg : BFlat g e) (x : AbsOp X) (y : AbsOp Y)
    (hx : BRep (toPt X)) (hy : BRep (toPt Y)) :
    boxOp s (x.chain (flatOp f)) (y.chain (flatOp g)) =
      (boxOp (prod.isPullback ..) x y).chain (flatOp (prod.lift (u ≫ f) (v ≫ g))) := by
  have hv := hg.rep.comp hy
  have hw := (hy.base (prod.isPullback X Y).flip).comp hx
  rw [boxOp_left (prod.isPullback X V) s x _ hx hv
    _ hf.rep (h := prod.lift (u ≫ f) v) rfl rfl, flatOp_base hf]
  let b := prod.map (𝟙 X) g
  have t : IsPullback prod.snd b g prod.snd :=
    rect_factor (prod.isPullback ..).flip (prod.isPullback ..).flip rfl rfl
  have h₂ := hg.base t
  have h₁ := hf.base (leg s f)
  erw [← boxOp_flip _ _ _ hx hv,
    boxOp_left (prod.isPullback ..).flip (prod.isPullback ..).flip y x hy hx
      _ hg.rep (h := b) rfl rfl, flatOp_base hg, boxOp_flip _ _ _ hx hy,
    Op.chain_assoc _ _ _ hw h₂.rep h₁.rep (c := prod.lift (u ≫ f) (v ≫ g)) rfl,
    flatOp_thenAs h₂ h₁]

end

section

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  (p : ℕ) {X A T : Space k}

/-- Normalization on X. i : X → A chart, g : A → T ambient model map. -/
structure Factor (i : X ⟶ A) (g : A ⟶ T) (d : ℕ) (α : AbsOp X) : Prop where
  chart : OpenImm i
  pqp : PerfectQP A
  perfect : PerfectEquiv p g
  flat : BFlat (toPt T) d
  normalized (hg : BEquiv g) :
    α = ((flatOp _).chain hg.op).chain (flatOp i)

variable {p} [Fact p.Prime] [CharP k p] [PerfectRing k p]
  [FlatBasic k] [ChartedAPI k] [ChowModelAPI k] [QPFlatAPI k]
  {i : X ⟶ A} {g : A ⟶ T} {d : ℕ} {α : AbsOp X}

omit [FlatBasic k] in
lemma Factor.equiv (h : Factor p i g d α) : BEquiv g := by
  have := h.pqp.qcSepScheme
  have := ((QPFlatAPI.flat_pt _ _).mp h.flat).1
  exact h.perfect.bequiv

variable {Y B U : Space k} {j : Y ⟶ B} {h : B ⟶ U} {e : ℕ} {β : AbsOp Y}

lemma Factor.prod (H : Factor p i g d α) (K : Factor p j h e β)
    {Z : Space k} {u : Z ⟶ X} {v : Z ⟶ Y} (s : Rect u v) :
    Factor p (prod.lift (u ≫ i) (v ≫ j)) (prod.map g h) (d + e)
      (boxOp s α β) where
  chart := by
    have t : IsPullback prod.snd (prod.map (𝟙 A) j) j prod.snd :=
      rect_factor (prod.isPullback ..).flip (prod.isPullback ..).flip rfl rfl
    exact (H.chart.base (leg s i)).comp (K.chart.base t)
  pqp := H.pqp.prod K.pqp
  perfect R _ := (H.perfect R).prodMap (K.perfect R)
  flat := (H.flat.base (prod.isPullback ..)).comp K.flat
  normalized E := by
    have ha := H.equiv.proper.rep.comp H.flat.rep
    have hb := K.equiv.proper.rep.comp K.flat.rep
    rw [H.normalized H.equiv, K.normalized K.equiv,
      box_maps s H.chart.bsmooth.flat K.chart.bsmooth.flat _ _ ha hb,
      boxOp_equiv (prod.isPullback T U) (prod.isPullback ..) _ _ H.flat.rep K.flat.rep
        H.equiv K.equiv E rfl rfl]
    congr 2
    rw [boxOp, flatOp_base K.flat]
    exact flatOp_thenAs H.flat (K.flat.base (prod.isPullback ..).flip) _

end

section

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
  [FlatBasic k] [ChartedAPI k] [ChowModelAPI k] [QPFlatAPI k]
  {X A T : Space k} {i : X ⟶ A} {g : A ⟶ T} {d : ℕ} {α : AbsOp X}

lemma Factor.formula (h : Factor p i g d α) [Good A]
    {z : CH A} (hz : BM.push g z = fundamental T)
    {U : Space k} {u : U ⟶ X} (hu : BFlat u 0) :
    (α.chain (flatOp u)).eval (ptClass _) = (flatOp (u ≫ i)).eval z := by
  have fi := h.chart.bsmooth.flat
  have := h.flat.rep.source
  have hg := h.equiv
  have gz : (hg.op.eval (fundamental T)) = z :=
    (hg.bijective (.id_horiz g)).1 ((hg.push_op (.id_horiz g) _).trans hz.symm)
  rw [h.normalized hg,
    Op.chain_assoc _ _ _ (.of_good _) fi.rep hu.rep rfl, flatOp_thenAs fi hu,
    Op.chain, Op.thenAs_eval _ _ _ (hu.comp fi).rep,
    Op.chain, Op.thenAs_eval _ _ _ hg.proper.rep]
  exact congrArg _ gz

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source
