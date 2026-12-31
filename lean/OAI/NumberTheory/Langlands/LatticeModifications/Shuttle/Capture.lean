module

public import OAI.NumberTheory.Langlands.Roofs
public import OAI.NumberTheory.Langlands.PriceCuts
public import OAI.NumberTheory.Langlands.TriCat.Stable

/-!
# Sweeping criterion: capture and roofs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory

variable {C B D : TriCat.{0}}

/--
Capture the cut by mapping in from a smaller class. We may send outwards
by denominators, and this translation can be extended simultaneously to
finitely many outgoing maps. This extra flexibility is to shrink the
presentation itself to B.
-/
def Captures (P : Price D) (a : C ⥤ D) (i : B ⥤ C) (p : ℝ)
    (good : B → Prop) (W : C) : Prop :=
  ∀ (n : Type) [Finite n] (Y : n → B) (f : ∀ j, W ⟶ i.obj (Y j)),
  ∃ (W' : C) (g : W ⟶ W'), IsIso (a.map g) ∧
  (∀ j, ∃ (y : B) (s : Y j ⟶ y), IsIso (a.map (i.map s)) ∧
    ∃ t, f j ≫ i.map s = g ≫ t) ∧
  ∃ X Z, good X ∧ C.ext (i.obj X) W' Z ∧
    P.High p (a.obj (i.obj X)) ∧ P.Low p (a.obj Z)

variable {P : Price D} {a : C ⥤ D} {i : B ⥤ C} {good : B → Prop}
    {p : ℝ} {W : C}

namespace Captures

lemma cut (h : Captures P a i p good W) :
    ∃ (W' : C) (g : W ⟶ W'), IsIso (a.map g) ∧ ∃ X Z,
      good X ∧ C.ext (i.obj X) W' Z ∧
      P.High p (a.obj (i.obj X)) ∧ P.Low p (a.obj Z) := by
  obtain ⟨W',g,hg,-,e⟩ := h (Fin 0) Fin.elim0 (fun j => Fin.elim0 j)
  exact ⟨W',g,hg,e⟩

lemma high (h : Captures P a i p good W) (ea : TriCat.Exact a)
    (hw : P.High p (a.obj W)) (n : Type) [Finite n] (Y : n → B) (f : ∀ j, W ⟶ i.obj (Y j)) :
    ∃ (W' : C) (g : W ⟶ W'), IsIso (a.map g) ∧
      (∀ j, ∃ (y : B) (s : Y j ⟶ y), IsIso (a.map (i.map s)) ∧
        ∃ t, f j ≫ i.map s = g ≫ t) ∧
      ∃ (X : B) (k : i.obj X ⟶ W'), good X ∧ IsIso (a.map k) := by
  obtain ⟨_,g,hg,s,X,Z,hx,⟨k,_,t⟩,hi,lo⟩ := h n Y f
  refine ⟨_,g,hg,s,X,k,hx,(ea t).iso₁ ?_⟩
  have hc : P.IsCut p _ _ _ := ⟨hi,lo,_,_,ea t⟩
  exact hc.high_iff.mp (P.high_iso hw (asIso (a.map g)))

lemma preimage (h : Captures P a i p good W) (ea : TriCat.Exact a)
    (hw : P.High p (a.obj W)) :
    ∃ X, good X ∧ Nonempty (a.obj (i.obj X) ≅ a.obj W) := by
  obtain ⟨_,g,hg,-,X,k,hx,hk⟩ := h.high ea hw (Fin 0) Fin.elim0 (fun j => Fin.elim0 j)
  exact ⟨X,hx,⟨asIso (a.map k) ≪≫ (asIso (a.map g)).symm⟩⟩

end Captures

lemma pull {X Y Z : C} (ea : TriCat.Exact a)
    (s : Y ⟶ Z) (hs : IsIso (a.map s)) (g : X ⟶ Z) :
    ∃ (T : C) (u : T ⟶ X) (v : T ⟶ Y), IsIso (a.map u) ∧ u ≫ g = v ≫ s := by
  obtain ⟨_,k,t⟩ := C.cone s
  obtain ⟨_,u,e⟩ := C.fiber (g ≫ k)
  obtain ⟨v,hv⟩ := t.lift (k := u ≫ g) (by rw [Category.assoc,e.comp])
  exact ⟨_,u,v,(ea e).iso₁ ((ea t).iso₁_iff.mp hs),hv.symm⟩

def Liftable (a : C ⥤ D) {X Y} (f : a.obj X ⟶ a.obj Y) : Prop :=
  ∃ (Z : C) (s : Z ⟶ X) (g : Z ⟶ Y), IsIso (a.map s) ∧ a.map s ≫ f = a.map g

lemma Liftable.fork {K X Y : C} {f : a.obj X ⟶ a.obj Y} (ea : TriCat.Exact a)
    {g : a.obj K ⟶ a.obj X} (hg : IsIso g)
    (h : Liftable a g) (k : Liftable a (g ≫ f)) : Liftable a f := by
  obtain ⟨_,s,b,hs,e⟩ := h
  obtain ⟨_,t,c,ht,d⟩ := k
  obtain ⟨_,u,v,hu,p⟩ := pull ea t ht s
  refine ⟨_,u ≫ b,v ≫ c,?_,?_⟩
  · rw [a.map_comp, ← e]; infer_instance
  rw [a.map_comp, ← e, Category.assoc, Category.assoc, ← Category.assoc,
    ← a.map_comp, p, a.map_comp, Category.assoc, d, a.map_comp]

lemma Liftable.of_post {X Y Z : C} {f : a.obj X ⟶ a.obj Y} (ea : TriCat.Exact a)
    (s : Y ⟶ Z) (hs : IsIso (a.map s)) (t : X ⟶ Z)
    (e : f ≫ a.map s = a.map t) : Liftable a f := by
  obtain ⟨_,u,v,hu,p⟩ := pull ea s hs t
  refine ⟨_,u,v,hu,?_⟩
  rw [← cancel_mono (a.map s), Category.assoc, e, ← a.map_comp, p, a.map_comp]

lemma Captures.liftable (h : Captures P a i p good W) (ea : TriCat.Exact a)
    (ei : TriCat.Exact (i ⋙ a)) [i.Full] (hw : P.High p (a.obj W))
    {X Y : B} {f : a.obj (i.obj X) ⟶ a.obj (i.obj Y)}
    (u : W ⟶ i.obj X) (v : W ⟶ i.obj Y) (hu : IsIso (a.map u))
    (e : a.map u ≫ f = a.map v) : Liftable (i ⋙ a) (X := X) (Y := Y) f := by
  let pair : Bool → B := Bool.rec X Y
  let legs : ∀ j, W ⟶ i.obj (pair j) := Bool.rec u v
  obtain ⟨_,g,hg,s,K,k,-,hk⟩ := h.high ea hw Bool pair legs
  let r : a.obj (i.obj K) ≅ a.obj W :=
    asIso (a.map k) ≪≫ (asIso (a.map g)).symm
  have lift (j : Bool) : Liftable (i ⋙ a) (X := K) (Y := pair j)
      (r.hom ≫ a.map (legs j)) := by
    obtain ⟨_,b,hb,t,he⟩ := s j
    refine Liftable.of_post ei b hb (i.preimage (k ≫ t)) ?_
    simp only [Functor.comp_map, Category.assoc, Functor.map_preimage]
    change r.hom ≫ a.map (legs j) ≫ a.map (i.map b) = a.map (k ≫ t)
    rw [← a.map_comp, he]
    simp [r]
  have ll : Liftable (i ⋙ a) (X := K) (Y := Y) ((r.hom ≫ a.map u) ≫ f) := by
    erw [Category.assoc, e]
    exact lift true
  have hh : IsIso (r.hom ≫ a.map u) := by infer_instance
  exact Liftable.fork ei hh (lift false) ll

def Reaches (a : C ⥤ D) (U : C → Prop) : Prop :=
  ∀ W, ∃ (W' : C) (g : W ⟶ W'), IsIso (a.map g) ∧ U W'

lemma gapped_roof {U : C → Prop} (st : C.Stable U)
    (ea : TriCat.Exact a) (roof : HasRoofs a) (r : Reaches a U)
    {X Y : C} (x : U X) (y : U Y) (f : a.obj X ⟶ a.obj Y) :
    ∃ (W : C) (u : W ⟶ X) (v : W ⟶ Y), IsIso (a.map u) ∧ a.map u ≫ f = a.map v ∧ U W := by
  obtain ⟨Z,t,g,ht,h⟩ : ∃ (Z : C) (t : Y ⟶ Z) (g : X ⟶ Z),
      IsIso (a.map t) ∧ f ≫ a.map t = a.map g ∧ U Z := by
    obtain ⟨Z,t,g,ht,h⟩ := roof.cospans ea f
    obtain ⟨_,e,he,z⟩ := r Z
    refine ⟨_,t ≫ e,g ≫ e,?_,?_,z⟩
    · rw [a.map_comp]; infer_instance
    · rw [a.map_comp,a.map_comp,← h,Category.assoc]
  obtain ⟨_,i,T⟩ := C.cone t
  obtain ⟨_,u,V⟩ := C.fiber (g ≫ i)
  obtain ⟨v,hv⟩ := T.lift (k := u ≫ g) (by rw [Category.assoc,V.comp])
  refine ⟨_,u,v,(ea V).iso₁ ((ea T).iso₁_iff.mp ht),?_,?_⟩
  · rw [← cancel_mono (a.map t),Category.assoc,h.1,← a.map_comp,← a.map_comp,hv]
  · exact st.left ⟨_,_,V⟩ x (st.right ⟨_,_,T⟩ y h.2)

/-- The smaller class still gives the Verdier quotient. -/
lemma capture_roofs {U : C → Prop} (st : C.Stable U)
    (ea : TriCat.Exact a) (roof : HasRoofs a) (ess : a.EssSurj) (r : Reaches a U)
    (ei : TriCat.Exact (i ⋙ a)) [i.Full] (inU : ∀ X, U (i.obj X))
    (h : ∀ W, U W → ∃ p good, P.High p (a.obj W) ∧ Captures P a i p good W) :
    HasRoofs (i ⋙ a) ∧ (i ⋙ a).EssSurj := by
  constructor
  · intro X Y f
    obtain ⟨W,u,v,hu,e,w⟩ := gapped_roof st ea roof r (inU X) (inU Y) f
    obtain ⟨_,_,hw,s⟩ := h W w
    exact s.liftable ea ei hw u v hu e
  · constructor
    intro X
    obtain ⟨Y,⟨g⟩⟩ := ess.mem_essImage X
    obtain ⟨W,u,hu,w⟩ := r Y
    obtain ⟨_,_,hw,s⟩ := h W w
    obtain ⟨K,-,⟨k⟩⟩ := s.preimage ea hw
    exact ⟨K,⟨k ≪≫ (asIso (a.map u)).symm ≪≫ g⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
