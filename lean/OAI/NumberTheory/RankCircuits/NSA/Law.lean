/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Horizon

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-- Representable by an internal function. -/
def IsInternal {A : Obj.{u}} {B : Obj.{v}} (f : A → B) : Prop :=
  ∃ g : A ⟶ᵢ B, f = g

theorem isInternal_arr {A : Obj.{u}} {B : Obj.{v}} (f : A ⟶ᵢ B) :
    IsInternal (fun i => f i) := ⟨f,rfl⟩

structure Space where
  Carrier : Type u
  plot {I : Probe} : (I → Carrier) → Prop
  empty {I : Probe} (h : ¬Nonempty I) (x : I → Carrier) : plot x
  reindex {I J : Probe} {x : I → Carrier} (h : plot x)
    (r : J ⟶ᵢ I) : plot (fun j => x (r j))
  patch {I : Probe} (p : IPred I) {x y z : I → Carrier}
    (hx : plot x) (hy : plot y)
    (hl : ∀ i, i ∈ p → z i = x i)
    (hr : ∀ i, i ∉ p → z i = y i) : plot z


instance : CoeSort Space (Type u) := ⟨Space.Carrier⟩

theorem Space.locality (S : Space) {I : Probe} (p : IPred I)
    {x : I → S}
    (yes : ∀ r : I ⟶ᵢ I, (∀ i, r i ∈ p) → S.plot (fun i => x (r i)))
    (no : ∀ r : I ⟶ᵢ I, (∀ i, r i ∉ p) → S.plot (fun i => x (r i))) :
    S.plot x := by
  by_cases h : ∀ i, i ∈ p
  · simpa using yes (iid I) (fun _ => h _)
  by_cases g : ∀ i, i ∉ p
  · simpa using no (iid I) (fun _ => g _)
  obtain ⟨ry,hy,ey⟩ : ∃ r : I ⟶ᵢ I, (∀ i, r i ∈ p) ∧ (∀ i, i ∈ p → r i = i) := by
    standardize with g
    classical
    push Not at g
    obtain ⟨j,hj⟩ := g
    exact ⟨fun i => if p i then i else j,
      fun i => by dsimp; split <;> assumption, fun _ h => ite_eq_left h⟩
  obtain ⟨rn,hn,en⟩ : ∃ r : I ⟶ᵢ I, (∀ i, r i ∉ p) ∧ (∀ i, i ∉ p → r i = i) := by
    standardize with h
    classical
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact ⟨fun i => if p i then j else i,
      fun i => by dsimp; split <;> assumption, fun _ h => ite_eq_right h⟩


  exact S.patch p (yes ry hy) (no rn hn)
    (fun _ h => congrArg x (ey _ h).symm) (fun _ h => congrArg x (en _ h).symm)

/-- Plot semantics on α via map to a space. -/
class Law (α : Sort u) (S : outParam Space.{v}) where
  code : α → S

def Plot {I : Probe} {α : I → Sort u} {S : Space.{v}} [∀ i, Law (α i) S]
    (x : ∀ i, α i) : Prop := S.plot (fun i => Law.code (x i))

def Legal {α : Sort u} {S : Space.{v}} [Law α S] (x : α) : Prop :=
  ∀ (I : Probe), Plot (fun _ : I => x)

class AllLegal (α : Sort u) {S : Space.{v}} [Law α S] : Prop where
  legal_all : ∀ x : α, Legal x

export AllLegal (legal_all)

theorem Legal.plot {α : Sort u} {S : Space} [Law α S] {x : α} (h : Legal x)
    {I : Probe} : Plot (fun _ : I => x) := h I

section
variable {I : Probe} {α : I → Sort u} {S : Space} [∀ i, Law (α i) S]

theorem Plot.reindex {x : ∀ i, α i} (hx : Plot x) {J : Probe} (r : J ⟶ᵢ I) :
    Plot (fun j => x (r j)) := S.reindex hx r


theorem Plot.legal {x : ∀ i, α i} (hx : Plot x) (i : I) : Legal (x i) := by
  intro J
  have h := S.reindex hx (iconst J i)
  have eq : (fun j : J => Law.code (x (iconst J i j))) =
      fun _ => Law.code (x i) :=
    funext fun j => congrArg (fun k => Law.code (x k)) (iconst_apply ..)
  exact (congrArg S.plot eq).mp h

theorem plot_locality (p : IPred I) {x : ∀ i, α i}
    (yes : ∀ r : I ⟶ᵢ I, (∀ i, r i ∈ p) → Plot (fun i => x (r i)))
    (no : ∀ r : I ⟶ᵢ I, (∀ i, r i ∉ p) → Plot (fun i => x (r i))) :
    Plot x :=
  S.locality p (x := fun i => Law.code (x i)) yes no

end

def trivialSpace (α : Type u) : Space where
  Carrier := α
  plot _ := True
  empty _ _ := trivial
  reindex _ _ := trivial
  patch := by intros; trivial

/-- Law declaring all families plots (use with care). -/
@[implicit_reducible] def Law.trivial (α : Sort u) : Law α (trivialSpace Unit) := ⟨fun _ => ()⟩

instance (p : Prop) : Law p (trivialSpace Unit) := Law.trivial p
instance (p : Prop) : AllLegal p := ⟨fun _ _ => trivial⟩

theorem plot_proof {I : Probe} {p : I → Prop} (h : ∀ i, p i) : Plot h := trivial


@[implicit_reducible] def Law.pull {α : Sort u} {β : Sort v} {S : Space}
    [Law β S] (f : α → β) : Law α S :=
  ⟨fun x => Law.code (f x)⟩

instance {α : Sort u} {S : Space} [Law α S] (p : α → Prop) :
    Law (Subtype p) S := Law.pull Subtype.val

instance {α : Sort u} {S : Space} [Law α S] [AllLegal α] (p : α → Prop) :
    AllLegal (Subtype p) := ⟨fun x => legal_all x.val⟩

instance {α : Sort u} {S : Space} [Law α S] :
    AllLegal {x : α // Legal x} := ⟨fun x => x.property⟩

def Space.prod (S : Space.{u}) (T : Space.{v}) : Space where
  Carrier := S × T
  plot x := S.plot (fun i => (x i).1) ∧ T.plot (fun i => (x i).2)
  empty h _ := ⟨S.empty h _,T.empty h _⟩
  reindex h r := ⟨S.reindex h.1 r,T.reindex h.2 r⟩
  patch := by
    intro I p x y z hx hy hl hr
    exact ⟨S.patch p hx.1 hy.1 (fun _ h => congrArg Prod.fst (hl _ h))
        (fun _ h => congrArg Prod.fst (hr _ h)),
      T.patch p hx.2 hy.2 (fun _ h => congrArg Prod.snd (hl _ h))
        (fun _ h => congrArg Prod.snd (hr _ h))⟩


instance {α : Type u} {β : Type v} {S : Space} {T : Space} [Law α S] [Law β T] :
    Law (α × β) (S.prod T) := ⟨fun x => (Law.code x.1, Law.code x.2)⟩


instance {α : Type u} {β : Type v} {S : Space} {T : Space}
    [Law α S] [Law β T] [AllLegal α] [AllLegal β] :
    AllLegal (α × β) :=
  ⟨fun x I => ⟨legal_all x.1 I,legal_all x.2 I⟩⟩

instance {α : Type u} {β : α → Type v} {S : Space} {T : Space}
    [Law α S] [∀ x, Law (β x) T] :
    Law (Sigma β) (S.prod T) := ⟨fun x => (Law.code x.1, Law.code x.2)⟩

instance {α : Type u} {β : α → Type v} {S : Space} {T : Space}
    [Law α S] [∀ x, Law (β x) T] [AllLegal α] [∀ x, AllLegal (β x)] :
    AllLegal (Sigma β) :=
  ⟨fun x I => ⟨legal_all x.1 I,legal_all x.2 I⟩⟩


/-- Relation space for encoding functions. A family is a plot if,
also after reindexing, *any* permitted outputs form a plot when
inputs do. -/
def Space.hom (S : Space.{u}) (T : Space.{v}) : Space where
  Carrier := S → T → Prop
  plot {I} f :=
    ∀ (J : Probe) (r : J ⟶ᵢ I) (x : J → S) (y : J → T),
      S.plot x → (∀ j, f (r j) (x j) (y j)) → T.plot y
  empty h _ _ r _ _ _ _ := T.empty (fun ⟨j⟩ => h ⟨r j⟩) _
  reindex h r J e x y hx hxy :=
    h J (icomp r e) x y hx (fun j => by rw [icomp_apply]; exact hxy j)
  patch := by
    intro I p f g h hf hg hl hr J r x y hx hxy
    apply T.locality (icomp p r)
    · intro e he
      refine hf J (icomp r e) _ _ (S.reindex hx e) fun j => ?_
      have hy : r (e j) ∈ p := by
        change Truth _
        rw [← icomp_apply]
        exact he j
      rw [icomp_apply, ← hl _ hy]
      exact hxy _
    · intro e he
      refine hg J (icomp r e) _ _ (S.reindex hx e) fun j => ?_
      have hy : r (e j) ∉ p := by
        change ¬Truth _
        rw [← icomp_apply]
        exact he j
      rw [icomp_apply, ← hr _ hy]
      exact hxy _


instance {α : Sort u} {β : α → Type v} {S : Space} {T : Space}
    [Law α S] [∀ x, Law (β x) T] :
    Law (∀ x, β x) (S.hom T) :=
  ⟨fun f a b => ∃ x, Law.code x = a ∧ Law.code (f x) = b⟩

section
variable {I : Probe} {α : I → Sort u} {β : ∀ i, α i → Type v}
variable {S : Space} {T : Space}
variable [∀ i, Law (α i) S] [∀ i x, Law (β i x) T]

theorem plot_fun {f : ∀ i x, β i x}
    (h : ∀ (J : Probe) (r : J ⟶ᵢ I) (x : ∀ j, α (r j)), Plot x →
      Plot (fun j => f (r j) (x j))) :
    Plot f := by
  intro J r a b ha hab
  change ∀ j, ∃ x, Law.code x = a j ∧ Law.code (f (r j) x) = b j at hab
  have hs : ∃ x : ∀ j, α (r j), (∀ j, Law.code (x j) = a j) ∧
      (∀ j, Law.code (f (r j) (x j)) = b j) := by
    -- Choice for Sort u
    choose x hx hy using hab
    exact ⟨x,hx,hy⟩
  obtain ⟨x,hx,hy⟩ := hs
  rw [← funext hx] at ha
  rw [← funext hy]
  exact h J r x ha


theorem Plot.app {f : ∀ i x, β i x} (hf : Plot f) {x : ∀ i, α i} (hx : Plot x) :
    Plot (fun i => f i (x i)) :=
  hf I (iid I) _ _ hx (by
    intro i
    rw [iid_apply]
    exact ⟨_,rfl,rfl⟩)

end

section
variable {α : Sort u} {β : α → Type v} {S : Space} {T : Space}
variable [Law α S] [∀ x, Law (β x) T]

theorem legal_fun {f : ∀ x, β x}
    (h : ∀ (I : Probe) (x : I → α), Plot x → Plot (fun i => f (x i))) :
    Legal f :=
  fun _ => plot_fun (fun J _ => h J)

theorem Legal.app {f : ∀ x, β x} (hf : Legal f) {x : α} (hx : Legal x) :
    Legal (f x) :=
  fun _ => Plot.app hf.plot hx.plot

theorem Legal.map {f : ∀ x, β x} (hf : Legal f) {I : Probe} {x : I → α} (hx : Plot x) :
    Plot (fun i => f (x i)) :=
  Plot.app hf.plot hx

end


/-- Space for quotient constructions: encode via possible representatives.
A family is a plot if witnessed by a plot. -/
def Space.witness (S : Space.{u}) : Space where
  Carrier := S → Prop
  plot {I} c := ∃ w : I → S, S.plot w ∧ ∀ i, c i (w i)
  empty h _ :=
    ⟨fun i => (h ⟨i⟩).elim, S.empty h _, fun i => (h ⟨i⟩).elim⟩
  reindex h r :=
    let ⟨_,hw,hc⟩ := h
    ⟨_,S.reindex hw r,fun _ => hc _⟩
  patch := by
    classical
    rintro I p x y z ⟨a,ha,hxa⟩ ⟨b,hb,hyb⟩ hl hr
    refine ⟨fun i => if i ∈ p then a i else b i,
      S.patch p ha hb (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right h), fun i => ?_⟩
    dsimp
    split
    · rename_i h
      rw [hl _ h]
      exact hxa _
    · rename_i h
      rw [hr _ h]
      exact hyb _

/-- Law from a representation relation with a type with law. -/
@[implicit_reducible] def Law.present {α : Sort u} {β : Sort v}
    {S : Space} [Law α S] (R : α → β → Prop) : Law β S.witness :=
  ⟨fun b w => ∃ a, Law.code a = w ∧ R a b⟩


theorem plot_present {I : Probe} {α : I → Sort u} {β : I → Sort v}
    {S : Space} [∀ i, Law (α i) S] (R : ∀ i, α i → β i → Prop) (b : ∀ i, β i) :
    @Plot I β _ (fun i => Law.present (R i)) b ↔
      ∃ a, Plot a ∧ ∀ i, R i (a i) (b i) := by
  constructor
  · rintro ⟨w,hw,h⟩
    change ∀ i, ∃ x, Law.code x = w i ∧ R i x (b i) at h
    choose a ha hab using h
    rw [← funext ha] at hw
    exact ⟨_,hw,hab⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨_,ha,fun i => ⟨a i,rfl,h i⟩⟩

theorem legal_present {α : Sort u} {β : Sort v} {S : Space} [Law α S]
    {R : α → β → Prop} {a b} (ha : Legal a) (h : R a b) :
    @Legal β _ (Law.present R) b :=
  fun _ => (plot_present (fun _ => R) _).mpr ⟨_,ha.plot,fun _ => h⟩

end OAI.NumberTheory.RankCircuits.NSA
