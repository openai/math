module

public import OAI.NumberTheory.Transcendence.Geo.Betti.RelVanishing
public import OAI.NumberTheory.Transcendence.Geo.PD.ThomAPI

/-! # Thom comparison detecting relative vanishing
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.SFT.ThomPair

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

variable [Purity] [AnRegular]
  {S : Scheme.{0}} {X D U Y E V : SFT S} {r : ℕ}
  {i : D ⟶ X} {j : U ⟶ X} {k : E ⟶ Y} {l : V ⟶ Y}

/-- Suppose a map of smooth pairs, with Cartesian closed square of
expected codimension. If the relative group on ambients vanishes in
degree n and the relative group on centers vanishes in degree
n+1−2r, then on opens the relative group vanishes in degree n. -/
lemma rel_zero_open (h : ThomPair i j r) (h' : ThomPair k l r)
    {f : X ⟶ Y} {g : D ⟶ E} {p : U ⟶ V}
    (sq : IsPullback i g f k) (wp : j ≫ f = p ≫ l)
    {s : S.pt ℂ} {R : Type} [CommRing R] {n : ℤ}
    (hf : Subsingleton (relCohom R (f.an s) n))
    (hg : Subsingleton (relCohom R (g.an s) (n+1-2*r))) :
    Subsingleton (relCohom R (p.an s) n) := by
  obtain ⟨surj,inj⟩ := (relCohom_zero_iff (show (n-2*r)+1 = _ by omega)).mp hg
  have e : n-2*r + 2*r = n := by omega
  have e' : n+1-2*r + 2*r = n+1 := by omega
  have a : Function.Surjective (relPullH R _ _ _ _ (an_comm s wp) n) := by
    intro x
    obtain ⟨y,rfl⟩ := (h.thom s R e).surjective x
    obtain ⟨z,rfl⟩ := surj y
    exact ⟨_, h.relPullH_thom h' s sq wp e z⟩
  have b : Function.Injective (relPullH R _ _ _ _ (an_comm s wp) (n+1)) := by
    intro x y
    obtain ⟨x,rfl⟩ := (h'.thom s R e').surjective x
    obtain ⟨y,rfl⟩ := (h'.thom s R e').surjective y
    rw [h.relPullH_thom h' s sq wp, h.relPullH_thom h' s sq wp]
    intro hxy
    rw [inj ((h.thom s R e').injective hxy)]
  exact ((relPullH_mate _ rfl).mp ⟨a,b⟩).1.subsingleton

end AlgebraicGeometry.SFT.ThomPair
