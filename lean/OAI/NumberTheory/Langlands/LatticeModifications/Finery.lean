module

public import OAI.NumberTheory.Langlands.LatticeModifications.StampKey
public import OAI.NumberTheory.Langlands.LatticeModifications.Turn
public import OAI.NumberTheory.Langlands.AG.Orientation

/-! The marker transition rules. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E]

variable [ChowBM k] [Biv (Space k)] [Orientation k]
    [MarkerOrientation p k n E]

structure Polish {σ : E ≃ E} {w : List (Step n E)} {X : Space k}
    {f g : X ⟶ marked p k σ w} {t u l : ℕ}
    (i : over t l f ⟶ over u l g) : Prop where
  project : i ≫ uBranch.project .. = uBranch.project ..
  snd : i ≫ pb.snd .. = pb.snd ..
  portal : i ≫ uBranch.portal .. = uBranch.portal ..
  finite : FiniteMap i
  etale : Etale i
  orient : (uBranch.orient ..).thenAs (flatOp i) portal = uBranch.orient ..

variable (p k n E)

/-- Same clutch level; refine key precision. -/
class Refinery : Prop where
  lower {σ : E ≃ E} {w : List (Step n E)} {X : Space k}
      {f : X ⟶ marked p k σ w} {a t u l : ℕ}
      (hf : marked.MapsBounded f a) (r : MarkRange w a t l)
      (r' : MarkRange w a u l) (e : (u : ℕ∞) ≤ t) :
    Polish (lowerOver f e (le_refl (l : ℕ∞)))

  stamp {σ : E ≃ E} {w : List (Step n E)} {X : Space k}
      {f g : X ⟶ marked p k σ w} {j : J p k n σ} {a b t u l : ℕ}
      (r : MarkRange w a t l) (hf : marked.MapsBounded f a) (cf : ClosedImm f)
      (r' : MarkRange w b u l) (hg : marked.MapsBounded g b) (cg : ClosedImm g)
      (s : j.Stamp t u) (e : g ≫ marked.translate j w = f) :
    Polish (stampOver (l := l) s e)

variable [JetOrientation p k n E] [ChainOrientation p k n E]
    [MarkerAPI p k n E]

/-- Increase clutch precision. -/
class RiseLaw : Prop where
  orient {σ : E ≃ E} {w : List (Step n E)} {X : Space k} {f : X ⟶ marked p k σ w}
      {a t l m : ℕ} (r : MarkRange w a t l) (hf : marked.MapsBounded f a)
      (h : (l : ℕ∞) ≤ m) :
    (orient t l f).thenAs
      ((returnLeg.orientLower ..).base (MarkerAPI.atlas_cart hf r h))
      (lowerOver_portal ..) = orient t m f

/-- Rotate at unchanged key precision. -/
class Swivel : Prop where
  turn {σ : E ≃ E} {u v : List (Step n E)} {X : Space k}
      {f : X ⟶ marked p k σ (u++v)}
      {g : X ⟶ marked p k σ (v.map (Step.map σ) ++ u)}
      {a b t l m : ℕ}
      (r : MarkRange (u++v) a t l) (hf : marked.MapsBounded f a)
      (r' : MarkRange _ b t m) (hg : marked.MapsBounded g b)

      (e : f ≫ marked.rotate .. = g)
      (h : uAtlas.Room v m l)
      (hx : BRep X.toPt) (x : Op X.toPt) :
    (pd t m g x).base (turnOver_cart h r hf e r' hg) = ((p : ℚ) ^ wordDim v) • pd t l f x

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch

