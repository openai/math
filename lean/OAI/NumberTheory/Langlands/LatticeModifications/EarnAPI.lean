module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crest
public import OAI.NumberTheory.Langlands.LatticeModifications.Writ
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Thin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Display

/-!
# Upgrade input for earned marker relations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG Space _root_.CategoryTheory Wall MvPolynomial

variable {R : Roster} {S : Shape R}

/-- The input for earning a Crested relation: direct equations in a Chow ring. -/
def Wall.Shape.Flare.CrestCrew {B : Type*} [CommRing B] [Algebra ℚ B]
    (f : S.Flare) (x : S.Panel → B)
    (Λ : MvPolynomial f.base.profile.Leg ℚ → ℚ) : Prop :=
  ∀ q e, e ≤ f.base.profile.dim → q + ∑ a, e a = f.m →
    ∀ p : MvPolynomial f.base.profile.Leg ℚ, p.IsHomogeneous q →
      f.scale • (f.base.train p e).normal x 0 =
        Λ (p * f.graphCoeff (f.base.profile.dim - e)) • f.seer.normal x 0

def Profile.Marker.highC {l : ℕ} {E : Type} {P : Profile l E} {a : Mosaic P.word}
    {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    (z : P.Marker a k) {ι : Type} (idx : P.Panel ≃ ι) (i : ι) : A z.C :=
  A.pull z.ι (z.high idx i)

class Rialto.EarnAPI (R : Roster)
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] : Prop where
  inset {S : Shape R} {l : ℕ} {E : Type} {P : Profile l E} {a : Mosaic P.word}
    {z : P.Marker a R.k} {idx : P.Panel ≃ S.Panel} {b : Regalia S.Panel}
    {I : QC (P.castSpace a R.k)} {i : I ⟶ QC.unit _}
    {f : Brocade S} {bare : Brocade S} {A : Ordnance S}
    {c : f.Seal A.D} {c₀ : bare.Seal A.D} {n : ℕ+}
    {σ : Type} [Finite σ] {d : Dial S σ} {u : S.Panel → σ → ℝ}
    (cu : Bev.Cuts z.ι i) (wr : z.Writ idx b)
    (fr : f.Renders bare A c c₀ n (z.deskP idx) (P.deskQ idx I))
    (tm : f.Trade A c n) (tb : bare.Trade A c₀ n)
    (ba : A.Body) (hd : d.Valid) (hu : d.Lifts u) :
    f.Inset bare A d c₀ c n u b ∧ f.Thin A d c n u z.m
  crested {S : Shape R} {l : ℕ} {E : Type} {P : Profile l E} {a : Mosaic P.word}
    {z : P.Marker a R.k} {idx : P.Panel ≃ S.Panel} {b : Regalia S.Panel}
    {I : QC (P.castSpace a R.k)} {i : I ⟶ QC.unit _}
    {f : S.Flare} {bare : Brocade S} {A : Ordnance S}
    {c : f.Seal A.D} {c₀ : bare.Seal A.D} {n : ℕ+}
    {σ : Type} [Finite σ] {d : Dial S σ} {u : S.Panel → σ → ℝ}
    (cu : Bev.Cuts z.ι i) (wr : z.Writ idx b)
    (fr : f.Renders bare A c c₀ n (z.deskP idx) (P.deskQ idx I))
    (tm : f.Trade A c n) (tb : bare.Trade A c₀ n)
    (ba : A.Body) (hd : d.Valid) (hu : d.Lifts u)
    {Λ : MvPolynomial f.base.profile.Leg ℚ → ℚ}
    (crew : f.CrestCrew (z.highC idx) Λ) :
    f.Crested A d c n u Λ

end OAI.NumberTheory.Langlands.LatticeModifications
