module

public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionCanopy
public import OAI.NumberTheory.Langlands.LatticeModifications.Crossing

/-!
# Induction through twin walks
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory Supply Travel
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {D : Depot K}
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {β : TempoBand U} {γ : TempoBand V}
variable {A : S.Patch} {B : T.Patch} {g F : Face}

variable {i j : S.Pad U} {a : Face}

namespace Years.Ground

omit [Serre.Available] in
lemma shrink (h : x.Ground β p s A g F) (ne : a.Nonempty) (le : a ⊆ g) :
    x.Ground β p s A a F :=
  ⟨h.toSunrise, ne, le.trans h.sub⟩

omit [Serre.Available] in
lemma fits_shrink (le : a ⊆ g) (hi : A.Fits β g F i) :
    A.Fits β a F i :=
  Theme.Patch.fits ⟨le.trans hi.pal.1,hi.pal.2⟩ hi.in_time hi.works

theorem story [Theme.GrowLaw] (h : x.Ground β p s A g F) (l : D.BasicLaw)
    (ne : a.Nonempty) (le : a ⊆ g)
    (P : ∀ m n, ((D.Venue U x a m).C ⟶ (D.Venue U x a n).C) →
      ((D.Venue U x g m).C ⟶ (D.Venue U x g n).C) → Prop)
    (inc : ∀ {m n}, x.Incl U p s a m n 1 → x.Incl U p s g m n 1 →
      P m n (D.incl U x a m n) (D.incl U x g m n))
    (comp : ∀ {m n r f g o p}, P m n f g → P n r o p → P m r (f ≫ o) (g ≫ p))
    (back : ∀ {m n f g}, P m n f g → ∀ [IsIso f] [IsIso g], P n m (inv f) (inv g))
    (hi : A.Fits β g F i) (hj : A.Fits β g F j) (ij : i.tempo ≤ j.tempo) :
    P _ _ (D.walk x A a F i j) (D.walk x A g F i j) := by
  have k := h.shrink ne le
  have cancel {m n r f g o p} [IsIso o] [IsIso p]
      (v : P m r (f ≫ o) (g ≫ p)) (w : P n r o p) :
      P m n f g := by simpa using comp v (back w)
  have path {i j m} (t : A.Tile β g F i j m) :
      P _ _ (D.walk x A a F i j) (D.walk x A g F i j) := by
    have ta := k.reuse (fits_shrink le t.src) (fits_shrink le t.tgt) t t.station.works
    have f := k.step l ta
    have g := h.step l t
    have := f.iso
    have := g.iso
    refine cancel ?_ (inc f.right g.right)
    rw [f.eq,g.eq]
    exact inc f.left g.left
  obtain ⟨r,z,_,_,e,_,⟨_,f⟩,⟨_,o⟩,⟨_,p⟩⟩ := h.canopy hi hj ij
  have lt := k.tracks l
  have rt := h.tracks l
  have ai := fits_shrink le hi
  have aj := fits_shrink le hj
  have az := fits_shrink le p.tgt
  have := lt.iso aj az e.symm
  have := rt.iso hj p.tgt e.symm
  refine cancel ?_ (path p)
  rw [lt.comp ai aj az ij e.ge, rt.comp hi hj p.tgt ij e.ge,
    ← lt.comp ai (fits_shrink le f.tgt) az f.step.1 o.step.1,
    ← rt.comp hi f.tgt p.tgt f.step.1 o.step.1]
  exact comp (path f) (path o)

end Years.Ground
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
