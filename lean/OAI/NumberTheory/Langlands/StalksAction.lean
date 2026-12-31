module

public import OAI.NumberTheory.Langlands.Swing
public import OAI.NumberTheory.Langlands.Stalks.Unpack
import OAI.NumberTheory.Langlands.FunctorExt
import OAI.NumberTheory.Langlands.AFExact

/-!
# Action of germ categories on tensor functors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Stalks

open scoped Ac
open Filter

variable {I : Type} {l : Filter I} {C D : I → Ac.{0}}


open scoped Swing

variable [∀ i, Tensor (C i)] [∀ i, Tensor (D i)]
  {A B E : Ac.{0}} [Tensor A] [Tensor B] [Tensor E]

theorem map_seq {E : I → Ac.{0}} [∀ i, Tensor (E i)]
    (F : ∀ i, TFun (C i) (D i)) (G : ∀ i, TFun (D i) (E i)) :
    map (l := l) F ⋙ₜ map G = map (fun i => F i ⋙ₜ G i) := by
  refine TFun.hext (fun _ => rfl) (fun f => ?_) (fun _ _ => HEq.rfl) HEq.rfl
  cases f using morElim; exact HEq.rfl

abbrev act (l : Filter I) (F : TFun A B) : TFun (Fixed l A) (Fixed l B) :=
  map fun _ => F

theorem act_seq (F : TFun A B) (G : TFun B E) :
    act l F ⋙ₜ act l G = act l (F ⋙ₜ G) := map_seq ..

theorem pre_point (F : TFun A B) (G : ∀ i, TFun B (C i)) :
    F ⋙ₜ point (l := l) G = point (fun i => F ⋙ₜ G i) :=
  rfl

theorem point_map (F : ∀ i, TFun A (C i)) (G : ∀ i, TFun (C i) (D i)) :
    point (l := l) F ⋙ₜ map G = point (fun i => F i ⋙ₜ G i) :=
  rfl
theorem constant_act (F : TFun A B) :
    constant l A ⋙ₜ act l F = F ⋙ₜ constant l B := by
  simp [constant, act, point_map, pre_point, TFun.seq_id, TFun.id_seq]

def mapTI {F G : ∀ i, TFun (C i) (D i)} (j : ∀ i, TI (F i) (G i)) :
    TI (map (l := l) F) (map G) where
  app X := iso fun i => (j i).app (X i)
  natural f := by
    cases f using morElim
    exact Stalks.G.all fun i => (j i).natural _
  mul X Y := Stalks.G.all fun i => (j i).mul (X i) (Y i)
  unit := Stalks.G.all fun i => (j i).unit

def pointTI {F G : ∀ i, TFun A (C i)} (j : ∀ i, TI (F i) (G i)) :
    TI (point (l := l) F) (point G) where
  app X := iso fun i => (j i).app X
  natural f := Stalks.G.all fun i => (j i).natural f
  mul X Y := Stalks.G.all fun i => (j i).mul X Y
  unit := Stalks.G.all fun i => (j i).unit

theorem _root_.OAI.NumberTheory.Langlands.Swing.act {F G : TFun A B} (h : F ≋ₜ G) (l : Filter I) :
    act l F ≋ₜ act l G :=
  let ⟨e⟩ := h
  ⟨mapTI fun _ => e⟩

theorem full {F : ∀ i, TFun (C i) (D i)} (h : ∀ i, (F i).Full) :
    (map (l := l) F).Full := by
  intro X Y f
  exact ⟨mk (fun i => (h i).preimage (rep f i)), Eq.trans (G.all fun i =>
    (h i).map_preimage _) (mk_rep f)⟩

omit [∀ i, Tensor (C i)] in
theorem iso_iff {X Y : Cat l C} :
    Nonempty (IsoA X Y) ↔ ∀ᶠ i in l, Nonempty (IsoA (X i) (Y i)) := by
  constructor
  · rintro ⟨e⟩; exact iso_ae e
  · intro h
    have : ∀ᶠ i in l, ∃ f : Mor (X i) (Y i), f.IsIso :=
      h.mono fun _ ⟨e⟩ => ⟨_, e.hom_isIso⟩
    obtain ⟨f,h⟩ := exists_ae (fun _ => 0) this
    exact ⟨(isIso_mk.mpr h).iso⟩

theorem lift_full {P : TFun A (Fixed l E)} {K : TFun B E} (hk : K.Full) (hk' : K.Faithful)
    (h : ∀ X, ∀ᶠ i in l, ∃ Y, Nonempty (IsoA (K Y) (P X i))) :
    ∃ F : TFun A (Fixed l B), F ⋙ₜ act l K ≋ₜ P :=
  Swing.lift_full (full fun _ => hk) (faithful fun _ => hk') fun X => by
    obtain ⟨y,hy⟩ := exists_ae (fun _ => 0) (h X)
    exact ⟨y, iso_iff.mpr hy⟩

theorem _root_.OAI.NumberTheory.Langlands.Swing.of_act_full {P Q : TFun A (Fixed l B)} {K : TFun B E}
    (hk : K.Full) (hk' : K.Faithful) (h : P ⋙ₜ Stalks.act l K ≋ₜ Q ⋙ₜ Stalks.act l K) :
    P ≋ₜ Q := Swing.of_full (full fun _ => hk) (faithful fun _ => hk') h

theorem _root_.OAI.NumberTheory.Langlands.Swing.iso_ae {F G : TFun A (Cat l C)} (h : F ≋ₜ G) (X) :
    ∀ᶠ i in l, Nonempty (IsoA (F X i) (G X i)) :=
  let ⟨e⟩ := h
  Stalks.iso_ae (e.app X)

theorem _root_.OAI.NumberTheory.Langlands.Swing.short [Abel B] {F G : TFun A B} (h : F ≋ₜ G)
    {X Y Z} {f : Mor X Y} {g : Mor Y Z} (k : ShortExactA (F.map f) (F.map g)) :
    ShortExactA (G.map f) (G.map g) :=
  let ⟨e⟩ := h
  k.of_iso (e.app X) (e.app Y) (e.app Z) (e.natural _) (e.natural _)

theorem _root_.OAI.NumberTheory.Langlands.Swing.invert {F G : TFun A B} (h : F ≋ₜ G)
    {X Y} {f : Mor X Y} (k : (F.map f).IsIso) : (G.map f).IsIso := by
  obtain ⟨e⟩ := h
  have u := k.seq (e.app Y).hom_isIso
  rw [e.natural] at u
  exact u.of_seq_right (e.app X).hom_isIso

end OAI.NumberTheory.Langlands.Stalks
