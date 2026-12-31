module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Leaf
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Level

/-!
# Narrow an Era recipe chamber

Ready via `PairLeaf.ready`. Live/Async below. For Active use
`NarrowAPI`: assumes Async at least after narrowing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

open PIT Supply Emission Cuisine Tide Stereo Filter

variable {I : Type} {S : Theme I} {U : UFrame I} {m : S.Records}
  {K : Ac.{0}} [Tensor K] {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
  {F G : Face} {t u : Twin}

  {M : Machine I}

namespace Leaf
variable (L : Leaf F G)
include L

lemma cut (A : Finset ℕ) : Leaf (F.onSlots A) (G.onSlots A) where
  sub _ c := by
    obtain ⟨h,w⟩ := Face.mem_onSlots.mp c
    exact Face.mem_onSlots.mpr ⟨L.sub h,w⟩
  slots := by rw [Face.slots_onSlots,Face.slots_onSlots,L.slots]

lemma shard {A} {a : Batch M.N} (h : Shard (m.station U F) A a) :
    Shard (m.station U G) A a :=
  h.mono fun _ h j => (h j).imp fun _ p =>
    ⟨p.1,p.2.1.trans (L.cut A).slots,(L.cut A).gate (m:=m) (U:=U) p.2.2⟩

lemma tandem {P : Lamps M} {A B q a} (h : Tandem (m.station U F) P A B q a) :
    Tandem (m.station U G) P A B q a :=
  ⟨L.shoal h.toShoal,L.white h.white,L.shard h.left,L.shard h.right,h.holds⟩

end Leaf

variable [Serre.Available.{0}] {P : Lamps M} {Z : Type} {r : Recipe U P Z}
  {a b : Qty → Prop}

lemma PairLeaf.wavy (L : PairLeaf t u)
    (w : ∀ q, a q → b q) (h : Async (m.station U u.face) u r b) :
    Async (m.station U t.face) t r a := by
  intro _ _ _ _ _ _ _ _ _ _ wa sx sy cur
  refine h (w _ wa) (L.whole.swell sx) (L.whole.swell sy) ?_
  rw [← L.x,← L.y]
  exact Tide.Route.change (fun hx hy _ e =>
    .edge (L.whole.tandem hx) (L.whole.tandem hy)
      (e.imp fun _ k => ⟨k.1,False.elim⟩)) cur

variable [GeneralizedBooleanAlgebra Z]

lemma Leaf.good (L : Leaf F G) (w : ∀ q, a q → b q)
    {fee} (h : r.Good (m.station U G) b fee) : r.Good (m.station U F) a fee where
  earns wa s := h.earns (w _ wa) (L.swell s)
  sends wa s wb t := h.sends (w _ wa) (L.swell s) (w _ wb) (L.swell t)

lemma Leaf.live (L : Leaf F G) (w : ∀ q, a q → b q)
    (h : Live (m.station U G) r b) : Live (m.station U F) r a :=
  h.imp fun _ p => ⟨L.good w p.1,fun z => (p.2 z).mono fun q => w q⟩

/-- Restrict Level to Active when async switching is available at least
after restriction (for example via PairLeaf.wavy). -/
class NarrowAPI : Prop where
  active {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {t u : Twin} {m : S.Records}
      {Z : Type} [GeneralizedBooleanAlgebra Z] {σ : Strait t} {β : Strait u}
      {r : Recipe U (x.lamp m) Z} :
    Ready U p s u m → PairLeaf t u → σ.Sound →
    (∀ q, σ.Wide q → β.Wide q) → Level β m r →
    Async (m.station U t.face) t r σ.Wide → Tide.Active σ m r


omit [Serre.Available]

/-! Typical shapes of interest: shrink colors in a slot keeping its hub. -/

structure Petal {G : Face} (σ : Bay G) (F : Face) : Prop where
  large : σ.Sound
  sub : F ⊆ G
  hub : σ.hub ∈ F

abbrev wing (σ : Bay G) (F : Face) : Bay F := ⟨σ.hub,σ.bound⟩

namespace Petal
variable {σ : Bay G}

lemma refl (h : σ.Sound) : Petal σ G := ⟨h,le_rfl,h.mem⟩

lemma singleton (h : σ.Sound) : Petal σ {σ.hub} :=
  ⟨h,Finset.singleton_subset_iff.mpr h.mem, Finset.mem_singleton_self _⟩

lemma sound (p : Petal σ F) : (wing σ F).Sound := by
  refine ⟨p.hub,Finset.Subset.antisymm ?_ ?_,p.large.nonneg⟩
  · exact (Finset.image_subset_image p.sub).trans (le_of_eq p.large.slots)
  exact Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ p.hub)

lemma leaf (p : Petal σ F) : Leaf F G :=
  ⟨p.sub,p.sound.slots.trans p.large.slots.symm⟩

lemma wide (p : Petal σ F) (q) (h : (wing σ F).Wide q) : σ.Wide q :=
  ⟨p.leaf.white h.1,h.2⟩

lemma within {F'} (p : Petal σ F) (p' : Petal σ F') (h : F ⊆ F') :
    Petal (wing σ F') F := ⟨p'.sound,h,p.hub⟩

end Petal

abbrev bud (t : Twin) (F G : Face) : Twin := ⟨t.x,t.y,F,G⟩

abbrev wings (σ : Strait t) (F G : Face) : Strait (bud t F G) :=
  ⟨σ.x,σ.y,σ.bound⟩

variable {σ : Strait t} (h : σ.Sound)
include h

lemma full_left : Petal σ.left t.fx := Petal.refl ⟨h.left,h.good.left,h.nonneg⟩

lemma full_right : Petal σ.right t.fy := Petal.refl ⟨h.right,h.good.right,h.nonneg⟩

variable (l : Petal σ.left F) (k : Petal σ.right G)
include l k

lemma wings_leaf : PairLeaf (bud t F G) t :=
  ⟨⟨h.good.ne,l.sound.slots,k.sound.slots⟩,h.good,rfl,rfl,l.sub,k.sub⟩

lemma wings_sound : (wings σ F G).Sound :=
  ⟨(wings_leaf h l k).small,l.hub,k.hub,h.nonneg⟩

lemma wings_wide (q) (hq : (wings σ F G).Wide q) : σ.Wide q :=
  ⟨(wings_leaf h l k).whole.white hq.1,hq.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Single
