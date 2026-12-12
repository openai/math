module

public import OAI.NumberTheory.Transcendence.Geo.Spread.AGp
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart

/-! # Uniform sequences of commutative groups

* `spread_agp` spreads a given AGp at the apex.
* `UnifAGp.spread_hom` spreads a morphism.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence

namespace AGp
open SFT

variable {S T : Scheme.{0}} {u : S ⟶ T} {G : AGp S} {H : AGp T}

lemma cartAdditive_of_add {a : SFT.Cart u G.alg H.alg}
    (w : (a.prod a).Comm a G.addHom H.addHom) : CartAdditive G H a := by
  intro R _ s t e x y
  subst t
  apply (H.rawEquiv _).injective
  have z := w.pt (pairPt (G.rawEquiv _ x) (G.rawEquiv _ y))
  simp at z
  exact z

variable {X : SFT S} {e : base S ⟶ X} {a : X.prod X ⟶ X} {n : X ⟶ X}
    (h : Laws e a n)

set_option backward.isDefEq.respectTransparency false in
lemma Laws.addHom : h.obj.addHom = a := by
  apply h.obj.run_ext
  intro R _ s x
  rw [run_addHom]
  change a.pt (pairPt ((fst X X).pt x) ((snd X X).pt x)) = a.pt x
  simp


lemma laws_obj (G : AGp S) : G.laws.obj = G := by
  have he : @G.laws.obj.grp = @G.grp := by
    funext R _ s
    apply AddCommGroup.ext
    funext x y
    exact G.addHom_pair x y
  cases G
  exact AGp.mk.injEq .. |>.mpr ⟨rfl, heq_of_eq he⟩

end AGp

namespace Spread
variable {I : Type} [Preorder I] {c d : I} (S : Tower (WithTop I))

lemma Unif.Hom.of_eq {S : Tower (WithTop I)} {X Y : ∀ i : Scope c, SFT (S.obj i.idx)}
    {UX : Unif S X} {UY : Unif S Y} {f g : ∀ i, X i ⟶ Y i}
    (hg : UX.Hom UY g) (h : ∀ i, f i = g i) : UX.Hom UY f :=
  (funext h).symm ▸ hg

structure UnifAGp (G : ∀ i : Scope c, AGp (S.obj i.idx)) where
  alg : Unif S (fun i => (G i).alg)
  hom_add : (alg.prod alg).Hom alg (fun i => (G i).addHom)


namespace UnifAGp

variable {S} {G H K : ∀ i : Scope c, AGp (S.obj i.idx)}
    (UG : UnifAGp S G) (UH : UnifAGp S H)

def cart {i j : Scope c} (h : i ≤ j) :
    AGp.Cart (S.map h) (G j) (G i) :=
  ⟨UG.alg.cart h, AGp.cartAdditive_of_add (UG.hom_add.comm h)⟩

def res (h : c ≤ d) : UnifAGp S (fun i : Scope d => G (i.up h)) where
  alg := UG.alg.res h
  hom_add := UG.hom_add.res h

def Hom (f : ∀ i, G i ⟶ H i) : Prop :=
  UG.alg.Hom UH.alg (fun i => (f i).alg)

lemma hom_id : UG.Hom UG (fun i => 𝟙 (G i)) := by
  simpa [Hom] using UG.alg.hom_id

namespace Hom
variable {UG UH} {f : ∀ i, G i ⟶ H i} (hf : UG.Hom UH f)

include hf

lemma alg : UG.alg.Hom UH.alg (fun i => (f i).alg) := hf

lemma comm {i j : Scope c} (h : i ≤ j) :
    (UG.cart h).Comm (UH.cart h) (f j) (f i) :=
  hf.alg.comm h

lemma res (h : c ≤ d) : (UG.res h).Hom (UH.res h) (fun i => f (i.up h)) :=
  hf.alg.res h

lemma comp {UK : UnifAGp S K} {g : ∀ i, H i ⟶ K i}
    (hg : UH.Hom UK g) : UG.Hom UK (fun i => f i ≫ g i) := by
  simpa [Hom] using hf.alg.comp hg.alg

lemma eq [IsDirectedOrder I] [S.Good] {g : ∀ i, G i ⟶ H i}
    (hg : UG.Hom UH g) (h : f ⊤ = g ⊤) :
    ∀ᶠ i in stages (Scope c), f i = g i :=
  (hf.alg.eq hg.alg (congrArg AGp.Hom.alg h)).mono (fun _ he => AGp.alg_injective he)

end Hom

theorem spread_hom [IsDirectedOrder I] [S.Good] (f : G ⊤ ⟶ H ⊤) :
    From c fun d h =>
      Lifts (fun i : Scope d => G (i.up h) ⟶ H (i.up h)) f
        ((UG.res h).Hom (UH.res h)) := by
  apply (UG.alg.spread_hom UH.alg f.alg).bind
  rintro d h ⟨g, hg⟩
  refine (((UG.res h).hom_add.comp hg).eq
    ((hg.prodMap hg).comp (UH.res h).hom_add) (AGp.comm_alg_addHom f)).from_scope.mono ?_
  intro b k hb
  refine .intro (fun i => AGp.ofAlg _ _ (g.val (i.up k)) ((AGp.isAdditive_iff ..).mpr (hb i)))
    (AGp.ofAlg_alg_self f) ?_
  unfold Hom
  exact (hg.res k).of_eq (fun i => AGp.ofAlg_alg ..)

end UnifAGp

variable [Nonempty I] [IsDirectedOrder I] [S.Good] [BasicFacts.{0}]

open Filter

theorem spread_agp (G : AGp (S.obj ⊤)) (fp : IsFP G.alg.π) :
    ∀ᶠ c in atTop,
      Lifts (fun i : Scope c => AGp (S.obj i.idx)) G (fun g => Nonempty (UnifAGp S g)) := by
  obtain ⟨c, X, ⟨U⟩⟩ := (spread_obj S G.alg fp).exists
  refine From.start c ?_
  apply (From.and ((Unif.base S c).spread_hom U G.zeroHom)
    (From.and ((U.prod U).spread_hom U G.addHom) (U.spread_hom U G.negHom))).bind
  rintro d hcd ⟨⟨e, he⟩, ⟨a, ha⟩, ⟨n, hn⟩⟩
  refine ((U.res hcd).laws he ha hn G.laws).from_scope.mono ?_
  intro b hdb hb
  refine .intro (fun i => (hb i).obj) (AGp.laws_obj G)
    ⟨⟨U.res (hcd.trans hdb), ?_⟩⟩
  exact (ha.res hdb).of_eq (fun i => (hb i).addHom)

end Spread

end OAI.NumberTheory.Transcendence
