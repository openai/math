module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Site.SealBasic
public import OAI.NumberTheory.Langlands.DG.ShapeCat

/-! # Lifting equations on a contravariant system -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.SealCell

open CategoryTheory Limits DG

/-- Indexed presheaf over a shape. Shape map composition strictly associative. -/
structure Layer (L : Shape) where
  obj {K} : (K ⟶ L) → Type
  pull {A B} {b : B ⟶ L} (f : A ⟶ B) : obj b → obj (f ≫ b)
  id {B} {b : B ⟶ L} (x : obj b) : pull (𝟙 B) x = x
  comp {A B C} {c : C ⟶ L} (f : A ⟶ B) (g : B ⟶ C) (x : obj c) :
    pull (f ≫ g) x = pull f (pull g x)

namespace Layer

variable {L : Shape} (S : Layer L)

def Injects {J : Type} [SmallCategory J] {F : J ⥤ Shape} (c : Cocone F) : Prop :=
  ∀ ⦃p : c.pt ⟶ L⦄ ⦃x y : S.obj p⦄,
    (∀ i, S.pull (c.ι.app i) x = S.pull (c.ι.app i) y) → x = y

def Glues {J : Type} [SmallCategory J] {F : J ⥤ Shape} (c : Cocone F) : Prop :=
  ∀ ⦃p : c.pt ⟶ L⦄ (x : ∀ i, S.obj (c.ι.app i ≫ p)),
    (∀ i j (f : i ⟶ j), S.pull (F.map f) (x j) ≍ x i) →
    ∃ u : S.obj p, ∀ i, S.pull (c.ι.app i) u = x i


abbrev box (K : Shape) := Σ p : K ⟶ L, S.obj p

def get {A B} (f : A ⟶ B) (x : S.box B) : S.box A :=
  ⟨_,S.pull f x.2⟩

theorem get_id {B} (x : S.box B) : S.get (𝟙 B) x = x :=
  Sigma.ext rfl (heq_of_eq (S.id x.2))

theorem get_comp {A B C} (f : A ⟶ B) (g : B ⟶ C) (x : S.box C) :
    S.get (f ≫ g) x = S.get f (S.get g x) :=
  Sigma.ext rfl (heq_of_eq (S.comp ..))

variable {J : Type} [SmallCategory J] {F : J ⥤ Shape}

structure Descends (c : Cocone F) : Prop where
  glue (a : ∀ i, S.box (F.obj i)) (w : ∀ i j (f : i ⟶ j), S.get (F.map f) (a j) = a i) :
    ∃ u : S.box c.pt, ∀ i, S.get (c.ι.app i) u = a i
  ext ⦃a b : S.box c.pt⦄ (h : ∀ i, S.get (c.ι.app i) a = S.get (c.ι.app i) b) : a = b

lemma descends {c : Cocone F} (hc : IsColimit c) (h : S.Injects c) (k : S.Glues c) :
    S.Descends c where
  ext := by
    rintro ⟨a,x⟩ ⟨b,y⟩ e
    obtain rfl : a = b := hc.hom_ext fun i => congrArg Sigma.fst (e i)
    exact Sigma.ext rfl (heq_of_eq (h (fun i => eq_of_heq (Sigma.ext_iff.mp (e i)).2)))

  glue a w := by
    obtain ⟨p,hp⟩ := (Demand.yoneda (𝟙 L)).glue hc (fun i => (a i).1)
      (fun i j f => congrArg Sigma.fst (w i j f))
    have e (i) : ∃ x : S.obj (c.ι.app i ≫ p), (⟨_,x⟩ : S.box _) = a i := by
      erw [show _ ≫ p = _ from hp i]
      exact ⟨(a i).2,rfl⟩
    choose x hx using e
    obtain ⟨u,hu⟩ := k x (fun i j f => by
      have := w i j f
      rw [← hx i, ← hx j] at this
      exact (Sigma.ext_iff.mp this).2)
    exact ⟨⟨p,u⟩,fun i => by
      rw [← hx i]
      exact Sigma.ext rfl (heq_of_eq (hu i))⟩

variable {S}

lemma Descends.transfer {c d : Cocone F}
    (hc : IsColimit c) (hd : IsColimit d) (h : S.Descends c) : S.Descends d where
  ext x y e := by
    have a : S.get (hc.desc d) x = S.get (hc.desc d) y := h.ext (fun i => by
      erw [← get_comp, ← get_comp, hc.fac]; exact e i)
    have := congrArg (S.get (hd.desc c)) a
    rw [← get_comp, ← get_comp, (show hd.desc c ≫ hc.desc d = 𝟙 _ from
      (hd.coconePointUniqueUpToIso hc).hom_inv_id), get_id, get_id] at this
    exact this
  glue a w := by
    obtain ⟨u,hu⟩ := h.glue a w
    exact ⟨S.get (hd.desc c) u, fun i => by erw [← get_comp, hd.fac, hu]⟩


variable (S)

def Cartesian : Prop :=
  ∀ ⦃J : Type⦄ [SmallCategory J] ⦃F : J ⥤ Shape⦄ ⦃c : Cocone F⦄, IsColimit c → S.Descends c

def demand (hc : S.Cartesian) : Demand L where
  obj := S.box
  p := Sigma.fst
  pull := S.get
  id := S.get_id
  comp := S.get_comp
  w _ _ := rfl
  glue h := (hc h).glue
  ext h _ _ k := (hc h).ext k

theorem lifts_iff {A B} (f : A ⟶ B) (b : B ⟶ L) (hc : S.Cartesian) :
    Lifts f (S.demand hc) b ↔ Function.Surjective (S.pull (b := b) f) := by
  constructor
  · intro h x
    obtain ⟨⟨b',y⟩,e,hb⟩ := h ⟨_,x⟩ rfl
    obtain rfl : b' = b := hb
    exact ⟨y,eq_of_heq (Sigma.ext_iff.mp e).2⟩
  · rintro h ⟨a,x⟩ ha
    obtain rfl : a = f ≫ b := ha
    obtain ⟨y,rfl⟩ := h x
    exact ⟨⟨_,y⟩,rfl,rfl⟩

theorem built_surjective {T K : Shape} {s : Site T} {k : K ⟶ L} {t : L ⟶ T}
    (hb : s.Built k t) (hc : S.Cartesian)
    (hf : ∀ ⦃A B⦄ (f : A ⟶ B), s.free f → ∀ b, Function.Surjective (S.pull (b := b) f))
    (hl : ∀ i (u : s.B i ⟶ L), s.ok i (u ≫ t) →
      Function.Surjective (S.pull (b := u) (s.tile i))) :
    Function.Surjective (S.pull (b := 𝟙 L) k) :=
  (S.lifts_iff _ _ hc).mp (hb _ (fun _ _ f h b => (S.lifts_iff _ _ _).mpr (hf f h b))
    _ (fun i u h => (S.lifts_iff _ _ _).mpr (hl i u h)))

end Layer
end OAI.NumberTheory.Langlands.LatticeModifications.SealCell
