module

public import OAI.NumberTheory.Langlands.LightboxNarrow
public import OAI.NumberTheory.Langlands.AG.Orientation

/-!
# Native film negative and changes of precision
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

open uBranch

variable {R : Roster}

structure Film (S : Shape R) (i : R.I) (T : Space R.k) where
  path : T ⟶ marked R.p R.k R.σ (S.profile i).word
  aux : T ⟶ S.auxiliary

variable {S : Shape R} {i : R.I} {T : Space R.k} {a : ℕ}

def film (f : T ⟶ Packet S i a) : Film S i T :=
  ⟨f ≫ prod.fst ≫ bounded.ι .., f ≫ prod.snd⟩

namespace Film

abbrev Stage (S : Shape R) (i : R.I) (l : ℕ) :=
  uAtlas R.p R.k R.σ (S.profile i).word l ×ₛ S.auxiliary

abbrev drop (S : Shape R) (i : R.I) {l m : ℕ} (e : (l : ℕ∞) ≤ m) :
    Stage S i m ⟶ Stage S i l :=
  prod.map (returnLeg.lower _ _ _ e) (𝟙 _)

variable (F : Film S i T)

abbrev leg (t l : ℕ) : over t l F.path ⟶ Stage S i l :=
  prod.lift (project ..) (pb.snd .. ≫ F.aux)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E]

def gloss (S : Shape R) (i : R.I) (l : ℕ) :
    Op (prod.fst : Stage S i l ⟶ _) :=
  S.auxOrient.base (prod.isPullback _ _).flip

def scan (t l : ℕ) (x : Op T.toPt) : Op (F.leg t l) :=
  (gloss S i l).divide rfl (pd _ _ _ x)

structure Changes : Prop where
  level {a t l : ℕ} (h : marked.MapsBounded F.path a) (r : MarkRange (S.profile i).word a t l) (x : Op T.toPt) :
    (gloss S i l).thenAs (F.scan t l x) rfl = pd t l F.path x
  rise {a t l m : ℕ} (h : marked.MapsBounded F.path a) (r : MarkRange (S.profile i).word a t l)
      (e : (l : ℕ∞) ≤ m) :
    ∃ s : IsPullback (lowerOver F.path le_rfl e) (F.leg t m) (F.leg t l) (drop S i e),
      ∀ x, (F.scan t l x).base s = F.scan t m x
  lower {a t u l : ℕ} (h : marked.MapsBounded F.path a)
      (r : MarkRange (S.profile i).word a t l) (r' : MarkRange (S.profile i).word a u l)
      (e : (t : ℕ∞) ≤ u) :
    let i' := lowerOver F.path e (le_refl (l : ℕ∞))
    FiniteMap i' ∧ Etale i' ∧
      ∃ ei : i' ≫ F.leg t l = F.leg u l, ∀ x,
        (F.scan t l x).thenAs (flatOp i') ei = F.scan u l x

end Film

variable (L : SlotLevel (S.profile i).word) (f : T ⟶ Packet S i L.a)

def boxFilm : over L.t L.l (film f).path ⟶ narrowSpace L f :=
  pb.lift
    (prod.lift (uBranch.map _ _ (f ≫ prod.fst) rfl)
      (pb.snd .. ≫ (film f).aux))
    (pb.snd ..)
    rfl

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E]

structure Reframes : Prop where
  bounded : marked.MapsBounded (film f).path L.a
  changes : (film f).Changes
  iso : IsIso (boxFilm L f)
  same : ∃ s : IsPullback (boxFilm L f) ((film f).leg L.t L.l) (narrow L f) (𝟙 _),
      ∀ x, (readN L f x).base s = (film f).scan L.t L.l x

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
