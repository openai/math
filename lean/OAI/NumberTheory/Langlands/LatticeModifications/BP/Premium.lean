module

public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Measure
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Bill

import OAI.NumberTheory.Langlands.LatticeModifications.BP.Transit

/-!
# Salaries for unnormalized charges
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BP

open CategoryTheory Lab DG

variable {ι κ : Type} {L : Lab ι} {M : Lab κ} {A : Scene L}
  (c : Seal.Mode) (p : Route ι κ) (X : Gadget A M)
  (s : Spec κ) (k r : ℝ) (x : (A.sec c).C.Obj → ℂ)

structure Premium : Prop where
  valid : Valid c p X
  pos : 0 < r
  net : Score c p X s k (r⁻¹ • x)

variable {c p X s k r x} [BookLaw]

theorem Premium.gross (h : Premium c p X s k r x) :
    Score c p X (s.reweight r) (r*k) x := by
  have := h.net.reweight h.valid h.pos.le
  rwa [smul_inv_smul₀ h.pos.ne'] at this

theorem Premium.isCharge (h : Premium c p X s k r x) :
    IsCharge (C := (A.sec c).C.triCat) x :=
  h.gross.isCharge h.valid

variable [SealLaw]

theorem Premium.separate {s' : Spec κ} {k' r' x'}
    (h : Premium c p X s k r x) (e : s.exact)
    (h' : Premium c p X s' k' r' x') (e' : s'.exact)
    (cmp : ∀ y, r • s.writer (X.V.P.χ y) = r' • s'.writer (X.V.P.χ y)) :
    x = x' :=
  h.gross.compare_exact h.valid e h'.gross e' cmp

variable [Price.InitialAPI]
  {I : Type} {U : UFrame I} {C : I → Scene L}
  {Z : ∀ i, Gadget (C i) M}
  {f : (A.sec c).C ⟶ (Venue.mix U (fun i => (C i).sec c)).C}

theorem Trip.premium (d : Trip c p X U Z f r) (hr : 0 < r)
    {z : ∀ i, ((C i).sec c).C.Obj → ℂ}
    (a : ∀ᶠ i in U.f, Score c p (Z i) s k (z i)) :
    Premium c p X s k r (Venue.bill U (fun i => (C i).sec c) f z) := by
  refine ⟨?_,hr,d.pull a⟩
  obtain ⟨_,_,_,_,_,_,_,fly,_⟩ := d
  exact fly.valid.1

end OAI.NumberTheory.Langlands.LatticeModifications.BP
