module

public import OAI.NumberTheory.Langlands.Sealed
import OAI.NumberTheory.Langlands.Heart
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Flush: fee control on period layers

Basic finite filtration from a period chain in a price heart. We phrase
it by induction over successive images; each layer receives a fee bound
uniform in the length of the chain.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Flush

open CategoryTheory Limits

variable {C D : TriCat.{0}} {P : Price C} {p q : ℝ}

@[expose] public section

/-- The possible layers at a step f : X ⟶ Y of a chain beginning at Z.
Use no coherence between steps when exploiting these. -/
structure Layer (P : Price C) (p q : ℝ) (Z : C) {X Y : C}
    (f : X ⟶ Y) (L : C) : Prop where
  phases : P.Ioc p q L
  kernel : ∃ (v : L ⟶ X) (Q : C) (i : X ⟶ Q),
    v ≫ f = 0 ∧ C.tri v i ∧ P.Low (p+1) Q
  bound {φ} : P.Fee φ → φ L ≤ (4 * φ Z + φ X) + φ Y

/-- Abstract n-step filtration, to feed averaging arguments. -/
inductive Layering (P : Price C) (p q : ℝ) (Good : C → Prop) : ℕ → C → Prop
  | nil {X} : IsZero X → Layering P p q Good 0 X
  | step {X Y L n} : P.Ioc p q X → C.ext L X Y → P.Ioc p q L → Good L →
      Layering P p q Good n Y → Layering P p q Good (n+1) X

end


variable {X Y Z : C} {a : Z ⟶ Y} {b : Y ⟶ X}

/-- Image factorization at an intermediate point. -/
private structure Image (P : Price C) (p q : ℝ) (a : Z ⟶ Y) (b : Y ⟶ X) : Prop where
  narrow : P.Ioc p q Y
  src : ∃ (A : C) (i : Y ⟶ A), C.tri a i ∧ P.High (p+1) A
  tgt : ∃ (B : C) (j : X ⟶ B), C.tri b j ∧ P.Low (p+1) B

private lemma Image.fee (h : Image P p q a b) {φ} (s : P.Fee φ) :
    φ Y ≤ 2 * φ Z + φ X := by
  obtain ⟨A,i,t,l⟩ := h.src
  obtain ⟨B,j,v,r⟩ := h.tgt
  obtain ⟨U,k,w⟩ := C.cone (a ≫ b)
  obtain ⟨_,_,e,_⟩ := t.oct v w
  obtain ⟨_,d⟩ := C.exists_susp Z
  linarith [(s.cut ⟨l,r,e.ext⟩).1, s.ext t.ext, s.ext (w.ext.rot d), s.susp d]

private lemma Image.zero (h : Image P p q a b) (x : P.Low (p+1) X) (z : a ≫ b = 0) :
    IsZero Y := by
  obtain ⟨_,_,t,l⟩ := h.src
  obtain ⟨_,_,v,r⟩ := h.tgt
  apply (IsZero.iff_id_eq_zero _).2
  apply P.lift_ext v r h.narrow.1
  rw [Category.id_comp, zero_comp]
  exact t.desc_zero (P.orth l x) z

private lemma Image.step (h : Image P p q a b) (lo : p ≤ q) (hi : q ≤ p+1)
    {W : C} (f : X ⟶ W) (w : P.Ioc p q W) :
    ∃ (L U : C) (s : Y ⟶ U) (d : U ⟶ W),
      C.ext L Y U ∧ Image P p q (a ≫ s) d ∧
      s ≫ d = b ≫ f ∧ Layer P p q Z f L := by
  obtain ⟨L,U,Q,k,s,d,r,e,t,v⟩ := Cuts.heart_factor (P := P.toCuts) (p := p)
    (X := ⟨Y,h.narrow.1,P.low_mono h.narrow.2 hi⟩)
    (Y := ⟨W,w.1,P.low_mono w.2 hi⟩)
    (.heart (b ≫ f))
  have ima : Image P p q (a ≫ s.unheart) d.unheart := by
    refine ⟨⟨U.2.1,P.low_left v.ext w.2 Q.2.2 (by linarith)⟩, ?_, _,_,v,Q.2.2⟩
    obtain ⟨_,_,u,l⟩ := h.src
    obtain ⟨_,z⟩ := C.exists_susp L.1
    obtain ⟨_,v⟩ := t.rot z
    obtain ⟨_,_,w⟩ := C.cone (a ≫ s.unheart)
    obtain ⟨_,_,y,_⟩ := u.oct v w
    exact ⟨_,_,w,P.high_ext y.ext l ((P.high_susp z).mpr L.2.1)⟩
  change s.unheart ≫ d.unheart = b ≫ f at e
  refine ⟨_,_,_,_,t.ext,ima,e,⟨L.2.1,P.low_left t.ext h.narrow.2 U.2.2 (by linarith)⟩,?_,?_⟩
  · obtain ⟨_,_,u,g⟩ := h.tgt
    obtain ⟨_,_,v⟩ := C.cone (k.unheart ≫ b)
    obtain ⟨_,_,y,_⟩ := t.oct u v
    exact ⟨_,_,_,by rw [Category.assoc, ← e, ← Category.assoc, t.comp, zero_comp],
      v,P.low_ext y.ext U.2.2 g⟩
  intro φ hφ
  obtain ⟨_,z⟩ := C.exists_loop U.1
  linarith [h.fee hφ, ima.fee hφ, hφ.ext (t.ext.rot' z), hφ.susp z]

/-- Induction along a chain whose composite dies. -/
public lemma flush {V : ℕ → C} {n : ℕ} (lo : p ≤ q) (hi : q ≤ p+1)
    (f : ∀ i, V i ⟶ V (i+1)) (x : ∀ i ≤ n, P.Ioc p q (V i))
    (g : ∀ i, V 0 ⟶ V i) (id : g 0 = 𝟙 _) (comp : ∀ i < n, g i ≫ f i = g (i+1))
    (kill : g n = 0)
    {Good : C → Prop}
    (good : ∀ i < n, ∀ L, Layer P p q (V 0) (f i) L → Good L) :
    Layering P p q Good n (V 0) := by
  suffices ∀ m i, i + m = n → ∀ {Y} {a : V 0 ⟶ Y} {b : Y ⟶ V i}, a ≫ b = g i →
      Image P p q a b → Layering P p q Good m Y from
    this _ 0 (zero_add _) ((Category.comp_id (𝟙 _)).trans id.symm)
      ⟨x _ (Nat.zero_le _),⟨_,_,C.id₁ _,P.high_zero _ (isZero_zero _)⟩,
       _,_,C.id₁ _,P.low_zero _ (isZero_zero _)⟩
  intro m
  induction m with
  | zero =>
    rintro i rfl Y a b e h
    exact .nil (h.zero (P.low_mono (x _ le_rfl).2 hi) (e.trans kill))
  | succ m ih =>
    intro i l Y a b e h
    obtain ⟨_,_,s,d,t,H,r,L⟩ := h.step lo hi (f i) (x _ (by omega))
    exact .step h.narrow t L.phases (good _ (by omega) _ L) (ih _ (by omega) (by
      rw [Category.assoc,r,← Category.assoc,e,comp i (by omega)]) H)

/-- If a period arrow reads a chain step (or factors through it), then
it kills all its layers. -/
public lemma Layer.kill {L : C} {f : X ⟶ Y} (h : Layer P p q Z f L)
    {F G : C ⥤ D} {Q : Price D} (d : P.Display Q F) (t : P.Display Q G)
    (s : F ⟶ G) {j} (e : F.map f ≫ j = s.app X) : s.app L = 0 := by
  obtain ⟨v,_,_,z,r,l⟩ := h.kernel
  apply Q.lift_ext (t.exact r) (t.low l) (d.high h.phases.1)
  rw [← s.naturality, ← e, ← Category.assoc, ← F.map_comp, z, d.exact.map_zero,
    zero_comp, zero_comp]

/-- Forget part of the layer data. -/
public lemma Layering.mono {R S : C → Prop} (h : R ≤ S) {n : ℕ}
    (g : Layering P p q R n X) : Layering P p q S n X := by
  induction g with
  | nil z => exact .nil z
  | step x t l r _ ih => exact .step x t l (h _ r) ih

public lemma Layering.phases {R : C → Prop} {n : ℕ}
    (g : Layering P p q R n X) : P.Ioc p q X := by
  cases g with
  | nil z => exact ⟨P.high_zero _ z,P.low_zero _ z⟩
  | step x => exact x

end OAI.NumberTheory.Langlands.Price.Flush
