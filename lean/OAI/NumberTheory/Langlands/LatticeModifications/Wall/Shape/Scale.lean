module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimOrient
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Track

/-!
# Orientation on the raw-to-trim bridge
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R)
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]

variable {m l : ℕ}

def bridgeOp [NeZero l] (h : S.Fits m l) : Op (S.bridge h) :=
  (S.trimOrient m).divide rfl (S.atlasOp l)

variable [TrimOrientLaws R]

lemma sound_lowerTrim (h : (m : ℕ∞) ≤ l) :
    Sound (S.trimOrient m) (S.trimOrient l) (S.lowerTrimOrient h) :=
  ⟨(S.strong_trimOrient _).rep,(S.strong_lowerTrimOrient _).rep,S.trimOrient_comp _⟩

lemma lowerTrimOrient_comp {n : ℕ} (h : (m : ℕ∞) ≤ l) (h' : (l : ℕ∞) ≤ n) :
    (S.lowerTrimOrient h).thenAs (S.lowerTrimOrient h') (S.lowerTrim_lowerTrim h h') =
      S.lowerTrimOrient (h.trans h') :=
  ((S.sound_lowerTrim h).trans (S.sound_lowerTrim h') _).unique
    (S.strong_trimOrient _) (S.sound_lowerTrim _)

variable [Good (pt R.k)] [AngleLaw R] [NeZero l]

lemma sound_bridge (h : S.Fits m l) :
    Sound (S.trimOrient m) (S.atlasOp l) (S.bridgeOp h) :=
  .divide _ (S.strong_trimOrient _) (S.atlas_strong _)

lemma bridgeOp_degree (h : S.Fits m l) :
    (S.bridgeOp h).HasDegree (R.jetDimens m - S.overhead l) := by
  convert (S.sound_bridge h).degree (S.strong_trimOrient _) (S.atlas_strong _) using 1
  omega

lemma bridgeOp_cross {m' l' : ℕ} [NeZero l'] (h : S.Fits m l) (h' : S.Fits m' l')
    (hm : (m : ℕ∞) ≤ m') (hl : (l : ℕ∞) ≤ l')
    {w : S.atlas l' ⟶ S.trim m}
    (p : S.bridge h' ≫ S.lowerTrim hm = w)
    (q : S.forget hl ≫ S.bridge h = w) :
    (S.lowerTrimOrient hm).thenAs (S.bridgeOp h') p =
      (S.bridgeOp h).thenAs (S.forgetOp hl) q :=
  ((S.sound_lowerTrim hm).trans (S.sound_bridge h') _).unique (S.strong_trimOrient _)
    ((S.sound_bridge h).trans (S.sound_forget hl) _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
