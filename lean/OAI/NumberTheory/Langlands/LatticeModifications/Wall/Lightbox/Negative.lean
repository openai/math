module

public import OAI.NumberTheory.Langlands.LightboxNarrow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Mixed

/-!
# Reading a smaller-supported negative
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {i : R.I} {a : ℕ}

variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E]

variable (L : SlotLevel (S.profile i).word) {T : Space R.k} (f : T ⟶ Packet S i L.a)

abbrev insertN {T' : Space R.k} (g : T' ⟶ T) :
    narrowSpace L (g ≫ f) ⟶ narrowSpace L f :=
  pb.lift (pb.fst ..) (pb.snd .. ≫ g) (pb.condition ..)

omit [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [MarkerOrientation R.p R.k R.n R.E] in
lemma insert_sq {T' : Space R.k} (g : T' ⟶ T) :
    IsPullback (pb.snd ..) (insertN L f g) g (pb.snd (target L) f) := by
  exact IsPullback.of_bot (by exact (pb.isPullback (target L) (g ≫ f)).flip) rfl
    ((pb.isPullback (target L) f).flip)

variable {U : Space R.k} (t : U ⟶ latSpace R.p R.k R.n R.E)

abbrev siteN := pb (farN L f) t

def seeN [Good U] [Good (siteN L f t)] (b : CH U) (x : Op T.toPt) :
    CH (siteN L f t) :=
  ((roomOrient L).thenAs (readN L f x) rfl).act (pb.isPullback _ t) b

structure Negative : Prop where
  proper : BProper T.toPt
  covers : BProper (narrow L f)
  branch (hf : ClosedImm f) : Branch (narrow L f)
  calibrated : (orientN L f).Calibrated (-(jetDim R.n R.E L.l : ℤ))
  rule (x : Op T.toPt) :
    (roomOrient L).thenAs (readN L f x) rfl =
      (x.base (prod.isPullback _ _)).thenAs (orientN L f) rfl
  bijective : Function.Bijective (readN L f)
  degree (x : Op T.toPt) (j : ℤ) :
    x.HasDegree (j - S.dim) ↔ (readN L f x).HasDegree j
  expand (x : Op T.toPt) (y : Bundle S i L.a) :
    assemble y = x.post f rfl ↔ interpret L y = (readN L f x).post (entrance L f) rfl
  bundle (x : Op T.toPt) : ∃! y, assemble y = x.post f rfl
  order (x : Op T.toPt) (y : Bundle S i L.a) (e : assemble y = x.post f rfl)
    (j : ℤ) : x.HasDegree (j - S.dim) → y.Order j
  larger {T' : Space R.k} {g : T' ⟶ T} (hg : BProper g) (x : Op T'.toPt) :
    readN L f (x.post g rfl) = (readN L (g ≫ f) x).post (insertN L f g) rfl
  cut {T' : Space R.k} {g : T' ⟶ T} (hg : BRep g) (c : Op g) (x : Op T.toPt) :
    readN L (g ≫ f) (x.thenAs c rfl) =
      (readN L f x).thenAs (c.base (insert_sq L f g)) rfl
  mixed : ∃ d : ℤ, (ClosedImm f → d = 0) ∧
    ∀ (D : View R.p R.k R.n R.E) {N : ℤ} (_ : D.r.High N) {t}, D.Lifts t →
    Good (siteN L f t) ∧
    ∀ [Good D.S] [Good (siteN L f t)] {b : CH D.S}, Duality b D.m →
      ∀ j : ℤ, j + d < N →
        Set.BijOn (seeN L f t b) {x | x.HasDegree (j - S.dim)}
          (grade (siteN L f t) (D.m + depth L - j))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
