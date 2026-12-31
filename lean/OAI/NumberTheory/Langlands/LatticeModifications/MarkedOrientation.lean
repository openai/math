module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkRange
public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasOrientation
public import OAI.NumberTheory.Langlands.AG.Op.Poincare

/-!
# Marker orientation
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k}

namespace uBranch

variable (t l : ℕ∞) {f : X ⟶ marked p k σ w} {g : Y ⟶ marked p k σ w}
    (a : X ⟶ Y) (e : a ≫ g = f)

def map (e : a ≫ g = f) : over t l f ⟶ over t l g :=
  pb.lift (pb.fst ..) (pb.snd .. ≫ a) (by rw [Category.assoc, e]; exact (pb.isPullback ..).w)

@[reassoc (attr := simp)]
lemma map_fst : map t l a e ≫ pb.fst .. = pb.fst .. := rfl

@[reassoc (attr := simp)]
lemma map_snd : map t l a e ≫ pb.snd .. = pb.snd .. ≫ a := rfl

@[reassoc (attr := simp)]
lemma map_project : map t l a e ≫ project .. = project .. := rfl

lemma pb_map : IsPullback (map t l a e) (pb.snd ..) (pb.snd ..) a :=
  .of_right (by rw [e, map_fst]; exact pb.isPullback ..) rfl (pb.isPullback ..)

lemma pb_map_portal : IsPullback (map t l a e) (portal ..) (portal ..) (prod.map a (𝟙 _)) := by
  have s : IsPullback (prod.map a (𝟙 (latSpace p k n E))) prod.fst prod.fst a :=
    .of_right (prod.isPullback ..).flip rfl (prod.isPullback ..).flip
  exact .of_bot (pb_map t l a e) rfl s

end uBranch

variable [BM (Space k)] [Biv (Space k)]

variable (p k n E) in
class MarkerOrientation where
  orient {σ : Equiv.Perm E} {w : List (Step n E)} (t l : ℕ)
    {X : Space k} (f : X ⟶ marked p k σ w) : Op (portal t l f)

variable [MarkerOrientation p k n E]

def uBranch.orient (t l : ℕ) (f : X ⟶ marked p k σ w) : Op (portal t l f) :=
  MarkerOrientation.orient ..

variable (p k n E) in
class MarkerOrientationLaws : Prop where
  calibrated {σ : Equiv.Perm E} {w : List (Step n E)} {a t l : ℕ}
    {X : Space k} {f : X ⟶ marked p k σ w}
    (r : MarkRange w a t l) (h : marked.MapsBounded f a) :
    (orient t l f).Calibrated (-(jetDim n E l : ℤ))
  base {σ : Equiv.Perm E} {w : List (Step n E)} {a t l : ℕ}
    {X Y : Space k} {f : X ⟶ marked p k σ w} {g : Y ⟶ marked p k σ w}
    (r : MarkRange w a t l) (h : marked.MapsBounded g a)
    (b : X ⟶ Y) (e : b ≫ g = f) :
    (orient t l g).base (pb_map_portal _ _ b e) = orient t l f


variable [JetOrientation p k n E] [ChainOrientation p k n E]

/-- The operation with branch support associated to a marked class
(as an operation over the point). -/
def uBranch.pd (t l : ℕ) (f : X ⟶ marked p k σ w) :
    Op X.toPt →ₗ[ℚ] Op (project t l f) :=
  Op.poincare (returnLeg.orient ..) (orient t l f)

end OAI.NumberTheory.Langlands.LatticeModifications
