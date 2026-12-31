module

public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.Star

/-!
# Descent for natural arrows on a cover

For extending out of a right exact functor, when the chosen
subcategory of generators has enough morphisms. Used twice in
constructing the window comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Nightfall

open scoped Ac

variable {C D E : Ac} [Abel D] [Abel E]

/-- Presentations by a covering functor, on a given class of objects.

For compatibility of presentations, we need (and have in
applications) the following weak lifting criterion: for a map into
the target of a cover, lift after changing source by an epi.
-/
structure Canopy (P : D → Prop) (F : AF C D) : Prop where
  present {X : D} : P X → ∃ (A B : C) (r : Mor A B) (p : Mor (F B) X),
    ExactA (F.map r) p ∧ p.Epic
  lift {A B : C} {X : D} (h : P X) (p : Mor (F B) X) (hp : p.Epic) (f : Mor (F A) X) :
    ∃ (Z : C) (u : Mor Z A) (v : Mor Z B), (F.map u).Epic ∧
      F.map u ≫ₐ f = F.map v ≫ₐ p

namespace Canopy
variable {P : D → Prop} {F : AF C D} {G H : AF D E}

theorem extendsOne (c : Canopy P F) (e : G.RightExact)
    (m : ∀ A, Mor (G (F A)) (H (F A)))
    (k : ∀ A B (f : Mor A B), G.map (F.map f) ≫ₐ m B = m A ≫ₐ H.map (F.map f)) :
    ∀ X, P X → ∃ t : Mor (G X) (H X), ∀ A (f : Mor (F A) X),
      G.map f ≫ₐ t = m A ≫ₐ H.map f := by
  intro X h
  obtain ⟨C₀,B,r,p,w,hp⟩ := c.present h
  have z : G.map (F.map r) ≫ₐ m B ≫ₐ H.map p = 0 := by
    rw [← Mor.seq_assoc,k,Mor.seq_assoc, ← H.map_seq,w.seq_eq_zero]; simp
  obtain ⟨t,b⟩ : ∃ t : Mor (G X) (H X), G.map p ≫ₐ t = m B ≫ₐ H.map p :=
    ⟨_, (e w hp).1.seq_desc (e.map_epic hp) _ z⟩
  refine ⟨t, fun A f => ?_⟩
  obtain ⟨Z,u,v,hu,j⟩ := c.lift h p hp f
  apply (e.map_epic hu).cancel.mp
  rw [← Mor.seq_assoc,← G.map_seq,j,G.map_seq,Mor.seq_assoc,b,
    ← Mor.seq_assoc,k,Mor.seq_assoc,← H.map_seq, ← j,H.map_seq,
    ← Mor.seq_assoc, ← k,Mor.seq_assoc]


theorem cover (c : Canopy P F) {X} (hx : P X) : ∃ A, ∃ p : Mor (F A) X, p.Epic := by
  obtain ⟨_,_,_,p,_,hp⟩ := c.present hx
  exact ⟨_,p,hp⟩

variable [SemTensor D] [StarTensor D]

theorem extendsPair (c : Canopy P F)
    (l : ∀ X : D, (tLeft X).RightExact) (r : ∀ X : D, (tRight X).RightExact)
    (m : ∀ A B, Mor (F A ⊗ₒ F B) (F A ⋆ₒ F B))
    (k : ∀ {A B C D} (f : Mor A C) (g : Mor B D),
      F.map f ⊗ₐ F.map g ≫ₐ m C D = m A B ≫ₐ F.map f ⋆ₐ F.map g) :
    ∀ X Y, P X → P Y →
      ∃ t : Mor (X ⊗ₒ Y) (X ⋆ₒ Y), ∀ A B (p : Mor (F A) X) (q : Mor (F B) Y),
        p ⊗ₐ q ≫ₐ t = m A B ≫ₐ p ⋆ₐ q := by
  intro X Y hx hy
  have u (A) : ∃ t : Mor (F A ⊗ₒ Y) (F A ⋆ₒ Y), ∀ B (q : Mor (F B) Y),
      F A ◁ₐ q ≫ₐ t = m A B ≫ₐ F A ◁ₛ q :=
    extendsOne (H := sLeft _) c (l _) (m A)
      (fun _ _ f => by simpa only [AF.map_aid] using! k (aid A) f) Y hy
  choose u hu using u
  have v (A B) (f : Mor A B) : F.map f ▷ₐ Y ≫ₐ u B = u A ≫ₐ F.map f ▷ₛ Y := by
    obtain ⟨Z,q,hq⟩ := c.cover hy
    have w := k f (aid Z)
    rw [AF.map_aid] at w
    have e : (F A ◁ₐ q).Epic := (l _).map_epic hq
    apply e.cancel.mp
    rw [← Mor.seq_assoc, wl_seq_wr, ← wr_seq_wl, Mor.seq_assoc,hu,
      ← Mor.seq_assoc, w, Mor.seq_assoc, swr_seq_swl,
      ← Mor.seq_assoc _ (u A),hu,Mor.seq_assoc,swl_seq_swr]
  obtain ⟨t,h⟩ := extendsOne (H := sRight _) c (r _) u v X hx
  refine ⟨t, fun A B p q => ?_⟩
  have hp : p ▷ₐ Y ≫ₐ t = u A ≫ₐ p ▷ₛ Y := h A p
  rw [← wl_seq_wr,Mor.seq_assoc,hp,← Mor.seq_assoc,hu,Mor.seq_assoc,swl_seq_swr]

end Canopy

variable [SemTensor C] [SemTensor D] [StarTensor D]

/-- Op-monoidal constraint into the star product. -/
structure Night (F : AF C D) where
  δ (A B : C) : IsoA (F (A ⊗ₒ B)) (F A ⋆ₒ F B)
  nat {A B A' B'} (f : Mor A A') (g : Mor B B') :
    F.map (f ⊗ₐ g) ≫ₐ (δ A' B').hom = (δ A B).hom ≫ₐ F.map f ⋆ₐ F.map g
  braid (A B : C) :
    F.map (tBraid A B).hom ≫ₐ (δ B A).hom = (δ A B).hom ≫ₐ (sBraid _ _).hom
  assoc (A B C) :
    (δ (A ⊗ₒ B) C).hom ≫ₐ (δ A B).hom ▷ₛ F C ≫ₐ (sAssoc _ _ _).hom =
      F.map (tAssoc A B C).hom ≫ₐ (δ A (B ⊗ₒ C)).hom ≫ₐ F A ◁ₛ (δ B C).hom

/-- Comparing the products using a covering functor. -/
structure Dawn (P : D → Prop) (F : STFun C D) extends Night F.toAF where
  left (X : D) : (tLeft X).RightExact
  right (X : D) : (tRight X).RightExact
  canopy : Canopy P F.toAF

namespace Dawn

variable {P : D → Prop} {F : STFun C D} (a : Dawn P F)

def pair (A B : C) := (F.mul A B).hom ≫ₐ (a.δ A B).hom

def comp (X Y : D) : Mor (X ⊗ₒ Y) (X ⋆ₒ Y) :=
  Classical.epsilon (fun t => ∀ A B (p : Mor (F A) X) (q : Mor (F B) Y),
    p ⊗ₐ q ≫ₐ t = a.pair A B ≫ₐ p ⋆ₐ q)

variable {X Y Z X' Y' : D}

theorem square (hx : P X) (hy : P Y) {A B} (p : Mor (F A) X) (q : Mor (F B) Y) :
    p ⊗ₐ q ≫ₐ a.comp X Y = a.pair A B ≫ₐ p ⋆ₐ q :=
  Classical.epsilon_spec (a.canopy.extendsPair a.left a.right a.pair
    (by intros; rw [pair,pair,← Mor.seq_assoc,F.mul_nat,Mor.seq_assoc,
        a.nat,Mor.seq_assoc]) X Y hx hy) A B p q


include a in
theorem tensor_epi {f : Mor X X'} {g : Mor Y Y'} (hf : f.Epic) (hg : g.Epic) :
    (f ⊗ₐ g).Epic := by
  rw [← wr_seq_wl]
  exact ((a.right _).map_epic hf).seq ((a.left _).map_epic hg)

theorem comp_nat (hx : P X) (hy : P Y) (hx' : P X') (hy' : P Y')
    (f : Mor X X') (g : Mor Y Y') :
    a.comp X Y ≫ₐ f ⋆ₐ g = f ⊗ₐ g ≫ₐ a.comp X' Y' := by
  obtain ⟨A,p,hp⟩ := a.canopy.cover hx
  obtain ⟨B,q,hq⟩ := a.canopy.cover hy
  apply (a.tensor_epi hp hq).cancel.mp
  rw [← Mor.seq_assoc, square _ hx hy, Mor.seq_assoc, ← sMap_seq,
    ← Mor.seq_assoc _ (f ⊗ₐ g), ← tMap_seq, square _ hx' hy']

theorem comp_braid (hx : P X) (hy : P Y) :
    a.comp X Y ≫ₐ (sBraid X Y).hom = (tBraid X Y).hom ≫ₐ a.comp Y X := by
  obtain ⟨A,p,hp⟩ := a.canopy.cover hx
  obtain ⟨B,q,hq⟩ := a.canopy.cover hy
  apply (a.tensor_epi hp hq).cancel.mp
  rw [← Mor.seq_assoc, square _ hx hy, ← Mor.seq_assoc _ (tBraid X Y).hom,
    tBraid_nat, Mor.seq_assoc, Mor.seq_assoc, square _ hy hx, sBraid_nat, pair, pair]
  simp only [Mor.seq_assoc]
  rw [← Mor.seq_assoc (a.δ A B).hom, ← a.braid]
  simp only [← Mor.seq_assoc,F.braid]

theorem comp_assoc (hx : P X) (hy : P Y) (hz : P Z) (hxy : P (X ⋆ₒ Y)) (hyz : P (Y ⋆ₒ Z)) :
    a.comp X Y ▷ₐ Z ≫ₐ a.comp (X ⋆ₒ Y) Z ≫ₐ (sAssoc X Y Z).hom =
    (tAssoc X Y Z).hom ≫ₐ X ◁ₐ a.comp Y Z ≫ₐ a.comp X (Y ⋆ₒ Z) := by
  obtain ⟨A,p,hp⟩ := a.canopy.cover hx
  obtain ⟨B,q,hq⟩ := a.canopy.cover hy
  obtain ⟨C,r,hr⟩ := a.canopy.cover hz
  apply (a.tensor_epi (a.tensor_epi hp hq) hr).cancel.mp
  rw [← Mor.seq_assoc, ← Mor.seq_assoc _ (tAssoc X Y Z).hom,
    tAssoc_nat, Mor.seq_assoc (tAssoc _ _ _).hom]
  have l : (p ⊗ₐ q) ⊗ₐ r ≫ₐ a.comp X Y ▷ₐ Z =
      (F.mul A B).hom ▷ₐ F C ≫ₐ ((a.δ A B).hom ≫ₐ p ⋆ₐ q) ⊗ₐ r := by
    rw [← tMap_seq, Mor.seq_aid, square _ hx hy, pair, Mor.seq_assoc,
      ← tMap_seq,Mor.aid_seq]
  have k : p ⊗ₐ q ⊗ₐ r ≫ₐ X ◁ₐ a.comp Y Z =
      F A ◁ₐ (F.mul B C).hom ≫ₐ p ⊗ₐ ((a.δ B C).hom ≫ₐ q ⋆ₐ r) := by
    rw [← tMap_seq,Mor.seq_aid,square _ hy hz,pair,Mor.seq_assoc,
      ← tMap_seq,Mor.aid_seq]
  rw [l,← Mor.seq_assoc _ (X ◁ₐ _), k]
  simp only [Mor.seq_assoc]
  rw [← Mor.seq_assoc _ (a.comp _ _), square _ hxy hz, square _ hx hyz]
  have l' : ((a.δ A B).hom ≫ₐ p ⋆ₐ q) ⋆ₐ r =
      (a.δ A B).hom ▷ₛ F C ≫ₐ (p ⋆ₐ q) ⋆ₐ r := by rw [← sMap_seq,Mor.aid_seq]
  have k' : p ⋆ₐ ((a.δ B C).hom ≫ₐ q ⋆ₐ r) =
      F A ◁ₛ (a.δ B C).hom ≫ₐ p ⋆ₐ q ⋆ₐ r := by rw [← sMap_seq,Mor.aid_seq]
  simp only [l',k',pair,Mor.seq_assoc,sAssoc_nat]
  rw [← Mor.seq_assoc _ (sAssoc _ _ _).hom, ← Mor.seq_assoc (a.δ (A ⊗ₒ B) C).hom,
    a.assoc]
  simp only [Mor.seq_assoc]
  rw [← Mor.seq_assoc _ (F.map _), ← Mor.seq_assoc, F.assoc]
  simp only [Mor.seq_assoc]

end Dawn
end OAI.NumberTheory.Langlands.Nightfall
