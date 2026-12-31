module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Relief

/-!
The porticos in the two approaches — via Ferry, via Journey — have
the compatibility for Relief.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open Shape Lamp Canal

variable {A : Ordnance S} {m n : ℕ} {B : Ordnance T}
  {M : Model (.plain S m) A.T} {U : Space R.k} {src : U ⟶ M.space}
  {P : Arch M (.plain T n) B.T src} {dot : Bows S T}
  {X : Space R.k} {G : GD X} {Y : A.Rig} {ω : X ⟶ Y.M.special.space}
  {O : Layer T} {p : Scan A.D O.reed}

variable {O₁ : Layer T} {O₂ : Layer S}
    {L : (mate A B).Cell O} {L₁ : (mate A B).Cell O₁} {L₂ : A.Cell O₂}
    {p₁ : Scan A.D O₁.reed} {p₂ : Scan A.D O₂.reed}
    {V : Space R.k} {v : V ⟶ L₂.M.space} {Q : Portico L₂.M L₁.M v}
    {s : Portico.Shift L₂.M v M src}

private lemma helm_base (h : Helm P Q s dot p₂ p₁) {C} (x : L₂.M.port v C) :
    (raw Q).app x = (T.forget (ENat.natCast_le_natCast.mpr h.deep)).app
      ((raw P).app (s.sp.app x)) :=
  congrArg (fun m => (m.app x.val.2).2) h.reflects.tgt

private lemma helm_actor (h : Helm P Q s dot p₂ p₁)
    {C} (a : (L₂.M.foyer v).arr C) :
    (Q.spMap.arr.app a).actor = Actor.lower (ENat.natCast_le_natCast.mpr h.deep)
      ((rawMap P).arr.app (s.spMap.arr.app a)).actor := by
  rw [raw_actor, Portico.sp_actor, Portico.sp_actor, h.reflects.actor]
  conv_rhs => rw [← comp_app s.spMap.arr, s.embark_comm]
  rfl


lemma outline (h : Helm P Q s dot p₂ p₁)
    {a : L.Arrow L₁} {b : L₂.Arrow Y.cell}
    (ha : a.layer.reed.Reads p₁ p) (hb : b.layer.reed.Reads Y.r.scan p₂)
    {w} (δ : GD.Map G (L₂.M.foyer v) w) {anchor : GD.Map G Y.M.special.gd ω}
    (c : Together (δ.trans (L₂.M.special.gd.restrictMap _)) (anchor.trans b.special.gdMap)) :
    Relief P dot anchor p (δ.trans s.spMap)
      (((δ.trans Q.spMap).trans a.special.gdMap).trans L.M.special.gdMap) where
  back := by
    refine ⟨b.map.trans s.map, ?_, (s.gate_together.pre δ).trans
      ((c.post s.map.special.gdMap).trans ?_)⟩
    · change b.map.layer.e * s.map.layer.e = _
      rw [b.unit,s.unit,mul_one]
    refine ⟨rfl,?_⟩
    ext _ x : 1
    exact Reframe.Arrow.ext rfl (Actor.lower_lower ..)
  low := a.layer.le.trans (ENat.natCast_le_natCast.mpr h.deep)
  base x := by
    simp only [Category.assoc,a.special.over,comp_app]
    refine (a.layer.reed.base _).trans ?_
    exact (congrArg _ (helm_base h _)).trans (T.forget_forget ..)
  actor k := by
    refine (Actor.lower_refl _).trans ?_
    exact (congrArg _ (helm_actor h _)).trans (Actor.lower_lower ..)
  bows _ _ _ _ _ x i j d m hit face := by
    simp only [Category.assoc,a.special.over,comp_app]
    have hit' : L₂.M.special.map.app ((L₂.M.gate v).app (w.app x)) = p₂.pick i d := by
      rw [← comp_app w,c.obj,comp_app,← comp_app b.special.map,b.special.over,comp_app,hit]
      exact hb i d
    exact (congrArg _ (h.bows (w.app x) i j d m hit' face)).trans (ha j d)

lemma Ferry.helm {σ τ : Type} [Finite σ] [Finite τ]
    {E : (mate A B).Edition σ} {F : A.Edition τ} {t : Tray E L₁} {u : Tray F L₂}
    {c g} (h : Ferry P dot c p₁ p₂ g Q t u) :
    ∃ s, Helm P Q s dot p₂ p₁ := by
  obtain rfl := h.level
  obtain ⟨s,z⟩ := h.reflects
  change Q.Reflects P s at z
  refine ⟨s,le_rfl,⟨?_,?_⟩,?_⟩
  · refine z.tgt.trans ?_
    ext _ x : 1
    exact Prod.ext rfl (T.forget_refl _).symm
  · intro _ a
    exact (z.actor a).trans (Actor.lower_refl _).symm
  · intro K _ _ _ _ x i j d m hit face
    refine h.bows x i j d m hit (Eq.trans ?_ face)
    exact congrArg (fun f => (f.app x.val.2).2) z.tgt

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
