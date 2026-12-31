module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoverInduction
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.AffOpen
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

open PrimeSpectrum

variable {k : Type} [CommRing k]

section affine
variable {X Y : Aff k} {ι : Type*} {U : ι → Aff k}

/-- Jointly surjective on spectra. -/
def Joint (f : ∀ i, U i ⟶ X) : Prop :=
  ∀ x : X.space, ∃ i y, spaceMap (f i) y = x

theorem PositiveFree.faithfullyFlat {f : Y ⟶ X} (hf : PositiveFree f) :
    let _ := affAlg f
    Module.FaithfullyFlat X.unop Y.unop := by
  intro _
  obtain ⟨_, ⟨b⟩⟩ := hf
  exact Module.FaithfullyFlat.of_linearEquiv _ _ b.repr

theorem PositiveFree.space_surjective {f : Y ⟶ X} (hf : PositiveFree f) :
    Function.Surjective (spaceMap f) := by
  let := affAlg f
  have := hf.faithfullyFlat
  exact comap_surjective_of_faithfullyFlat (A := X.unop) (B := Y.unop)

theorem IsPrincipal.space_range {f : Y ⟶ X} {a : X.unop} (hf : IsPrincipal f a) :
    Set.range (spaceMap f) = (basicOpen a : Set X.space) := by
  let := affAlg f
  change IsLocalization.Away a Y.unop at hf
  exact localization_away_comap_range _ _

variable {f : ∀ i, U i ⟶ X}

theorem PrincipalCover.joint (hf : PrincipalCover f) : Joint f := by
  obtain ⟨a, h, ha⟩ := hf
  intro x
  have : x ∈ ⨆ i, basicOpen (a i) := by rw [iSup_basicOpen_eq_top_iff.mpr h]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp this
  exact ⟨i, (ha i).space_range.ge hi⟩

theorem AffBasic.joint (hf : AffBasic f) : Joint f := by
  rcases hf with h | ⟨⟨⟨i⟩, _⟩, h⟩
  · exact h.joint
  · exact fun x => ⟨i, (h i).space_surjective x⟩

theorem Joint.open_le (hf : Joint f) {V W : affOpen X}
    (h : ∀ i, preimage (f i) V ≤ preimage (f i) W) : V ≤ W := by
  intro x hx
  obtain ⟨i, y, rfl⟩ := hf x
  exact @h i y hx

theorem Joint.ideal_top (hf : Joint f) {I : Ideal X.unop}
    (h : ∀ i, I.map (coeff (f i)) = ⊤) : I = ⊤ := by
  rw [← affD_eq_top_iff]
  apply top_unique
  exact hf.open_le (fun i => by rw [preimage_affD, h, affD_top]; exact le_top)

end affine

variable {D : Display k} [IsSite D] {X : D.Test}

theorem point_lift {S : Sieve X} (h : S ∈ D.J X) (x : X.base.space) :
    ∃ (Y : D.Test) (f : Y ⟶ X) (y : Y.base.space), S f ∧ spaceMap (baseMap f) y = x := by
  replace h := Built.of_mem h
  induction h with
  | leaf h => exact ⟨_, _, x, h, by simp⟩
  | node c _ ih =>
    obtain ⟨i, y, rfl⟩ := c.basic.joint x
    obtain ⟨Y, f, z, hf, rfl⟩ := ih i y
    exact ⟨Y, f ≫ c.f i, z, hf, by simp⟩

theorem Covering.joint {ι : Type*} {U : ι → D.Test} {f : ∀ i, U i ⟶ X}
    (hf : Covering f) : Joint (fun i => baseMap (f i)) := by
  intro x
  obtain ⟨Y, g, y, hg, rfl⟩ := point_lift hf x
  obtain ⟨i, a, rfl⟩ := Sieve.ofArrows.exists hg
  exact ⟨i, spaceMap (baseMap a) y, by simp⟩

theorem Locally.point {P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop} (h : Locally X P)
    (x : X.base.space) :
    ∃ (Y : D.Test) (f : Y ⟶ X) (y : Y.base.space),
      VFlat f ∧ P f ∧ spaceMap (baseMap f) y = x := by
  obtain ⟨c, hc⟩ := h.vcover
  obtain ⟨i, y, rfl⟩ := c.covering.joint x
  exact ⟨_, _, _, c.vflat i, hc i, rfl⟩

theorem Locally.open_le {V W : affOpen X.base}
    (h : Locally X (fun _ g => preimage (baseMap g) V ≤ preimage (baseMap g) W)) : V ≤ W := by
  obtain ⟨c, hc⟩ := h.vcover
  exact c.covering.joint.open_le hc

theorem Locally.ideal_top {I : Ideal X.base.unop}
    (h : Locally X (fun _ g => I.map (coeff (baseMap g)) = ⊤)) : I = ⊤ := by
  obtain ⟨c, hc⟩ := h.vcover
  exact c.covering.joint.ideal_top hc

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
