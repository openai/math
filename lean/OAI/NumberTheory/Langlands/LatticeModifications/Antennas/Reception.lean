module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Contact

/-! # Contact at a receiver station -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG CategoryTheory

variable {Q D C : Type} [SmallCategory D] [SmallCategory C]

/-- Receipt of the reading at a vertex. -/
structure Pin (s : Q → D ⥤ C) (fee : Q → C) (live : Q → Prop) where
  anchor : D
  calibrate (t) : live t → ((s t).obj anchor ≅ fee t)

namespace Pin

variable {s : Q → D ⥤ C} {fa fb : Q → C} {la lb : Q → Prop}
variable (a : Pin s fa la) (b : Pin s fb lb)

/-- An edge with a given fee behavior represented by an anchor arrow. -/
def Tuned (g : a.anchor ⟶ b.anchor)
    (f : ∀ t, la t → lb t → (fa t ⟶ fb t)) : Prop :=
  ∀ t h k, (s t).map g ≫ (b.calibrate t k).hom =
    (a.calibrate t h).hom ≫ f t h k

/-- Lift an edge to an arrow on anchors. -/
def Reads (f : ∀ t, la t → lb t → (fa t ⟶ fb t)) : Prop :=
  ∃ g, a.Tuned b g f

/-- Lift an isomorphism. -/
def ReadsIso (f : ∀ t, la t → lb t → (fa t ≅ fb t)) : Prop :=
  ∃ g : a.anchor ≅ b.anchor, a.Tuned b g.hom (fun t h k => (f t h k).hom)

variable {a b}

def Same (a a' : Pin s fa la) :=
  a.ReadsIso a' (fun _ _ _ => .refl _)

variable {a' : Pin s fa la} {b' : Pin s fb lb}

private theorem tuned_swap
    {f : ∀ t, la t → lb t → (fa t ⟶ fb t)}
    {i : a.anchor ≅ a'.anchor} {j : b.anchor ≅ b'.anchor}
    {g : a'.anchor ⟶ b'.anchor}
    (e : a.Tuned a' i.hom (fun _ _ _ => 𝟙 _)) (u : b.Tuned b' j.hom (fun _ _ _ => 𝟙 _))
    (h : a'.Tuned b' g f) :
    a.Tuned b (i.hom ≫ g ≫ j.inv) f := by
  intro t l m
  rw [Functor.map_comp,Functor.map_comp]
  have w := u t m m
  rw [Category.comp_id] at w
  rw [Category.assoc,Category.assoc,← w,
    ← Category.assoc ((s t).map j.inv), ← Functor.map_comp, Iso.inv_hom_id,(s t).map_id,
    Category.id_comp,h t l m, ← Category.assoc,e t l l,Category.comp_id]

theorem reads_swap (p : a.Same a') (q : b.Same b')
    {f : ∀ t, la t → lb t → (fa t ⟶ fb t)} (h : a'.Reads b' f) : a.Reads b f := by
  obtain ⟨_,e⟩ := p
  obtain ⟨_,u⟩ := q
  obtain ⟨_,w⟩ := h
  exact ⟨_,tuned_swap e u w⟩

theorem readsIso_swap (p : a.Same a') (q : b.Same b')
    {f : ∀ t, la t → lb t → (fa t ≅ fb t)} (h : a'.ReadsIso b' f) : a.ReadsIso b f := by
  obtain ⟨i,e⟩ := p
  obtain ⟨j,u⟩ := q
  obtain ⟨k,w⟩ := h
  exact ⟨i ≪≫ k ≪≫ j.symm,tuned_swap e u w⟩

end Pin

variable {A B T : Type} [SmallCategory A] [SmallCategory B] [SmallCategory T]

abbrev eval (x : A ⥤ T ⥤ C) (t : T) : A ⥤ C := x ⋙ (evaluation _ _).obj t

/-- A perspective on A provided by observations of its image in D. -/
abbrev Reception (s : Q → D ⥤ C) (q : Q → T) (α : A ⥤ D) (x : A ⥤ T ⥤ C) :=
  ∀ t, α ⋙ s t ≅ eval x (q t)

variable {s : Q → D ⥤ C} {q : Q → T}
variable {x : A ⥤ T ⥤ C} {y : B ⥤ T ⥤ C} {α : A ⥤ D} {β : B ⥤ D} {f : A ⥤ B}

variable {G H : Graph} {R : Roll G T C} {S : Roll H T C} {X : G.Rep A} {Y : H.Rep B}

abbrev pin (r : Reception s q α x) (a : R.Frame (X.post x)) (v : G.Obj) :
    Pin s (fun t => R.obj v (q t)) (fun t => R.live v (q t)) where
  anchor := α.obj (X.obj v)
  calibrate t h := (r t).app _ ≪≫ (a.vertex _).iso _ h

theorem pin_edge (r : Reception s q α x) (a : R.Frame (X.post x)) {v w} (e : G.edge v w) :
    (pin r a v).Tuned (pin r a w) (α.map (X.map e)) (fun t _ _ => R.stroke e (q t)) := by
  intro t h k
  change (α ⋙ s t).map (X.map e) ≫ ((r t).hom.app _ ≫ _) = (_ ≫ _) ≫ _
  rw [NatTrans.naturality_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (a.naturality e _ h k)

/-- Matching contact fees are represented on anchors. -/
def Contact.Lands (c : Contact R S)
    (r : Reception s q α x) (u : Reception s q β y)
    (a : R.Frame (X.post x)) (b : S.Frame (Y.post y)) : Prop :=
  ∀ p, (pin r a (c.left p)).ReadsIso (pin u b (c.right p))
    (fun t => c.iso p (q t))

/-- Crossing via one functorial leg, including specified contact anchors. -/
def Contact.LandsVia (c : Contact R S)
    (r : Reception s q α x) (u : Reception s q β y)
    (a : R.Frame (X.post x)) (b : S.Frame (Y.post y))
    (i : α ≅ f ⋙ β) : Prop :=
  ∀ p, ∃ h : f.obj (X.obj (c.left p)) ≅ Y.obj (c.right p),
    (pin r a (c.left p)).Tuned (pin u b (c.right p))
      (i.hom.app _ ≫ β.map h.hom)
      (fun t h k => (c.iso p (q t) h k).hom)

theorem Contact.LandsVia.lands {c : Contact R S} {r : Reception s q α x} {u : Reception s q β y}
    {a : R.Frame (X.post x)} {b : S.Frame (Y.post y)}
    {i : α ≅ f ⋙ β} (v : c.LandsVia r u a b i) :
    c.Lands r u a b :=
  fun p => let ⟨h,k⟩ := v p; ⟨i.app _ ≪≫ β.mapIso h,k⟩

abbrev listen (i : α ≅ f ⋙ β) (u : Reception s q β y) (peer : x ≅ f ⋙ y) :
    Reception s q α x :=
  fun t => Functor.isoWhiskerRight i _ ≪≫
    Functor.isoWhiskerLeft f (u t) ≪≫
    Functor.isoWhiskerRight peer.symm ((evaluation _ _).obj _)

theorem Contact.Heard.receive {c : Contact R S}
    {a : R.Frame (X.post x)} {b : S.Frame (Y.post y)}
    (g : c.Heard f a b) (i : α ≅ f ⋙ β) (u : Reception s q β y) :
    ∃ r : Reception s q α x, c.LandsVia r u a b i := by
  obtain ⟨peer,h⟩ := g
  refine ⟨listen i u peer, fun p => ?_⟩
  obtain ⟨j,w⟩ := h p
  refine ⟨j,fun t l k => ?_⟩
  change (s t).map (_ ≫ _) ≫ (u t).hom.app _ ≫ _ =
    (((s t).map (i.hom.app _) ≫ (u t).hom.app _ ≫ (peer.inv.app _).app _) ≫ _) ≫ _
  rw [Functor.map_comp]
  simp only [Category.assoc]
  erw [NatTrans.naturality_assoc (u t).hom j.hom, ← w,
    Iso.inv_hom_id_app_assoc (peer.app (X.obj (c.left p)))]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
