module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DepthProbe.Assay
public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Chart

/-! # On a site -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open Sites Display TopologicalSpace CategoryTheory
open scoped CompactlySupported

variable {X : Type} [TopologicalSpace X] {k : Type} [CommRing k] {D : Display k}
variable {M : Marks X D} {T : D.Test} {s t : Compacts X} {a b : Pattern X}
variable {p : DepthProbe X T.base.unop}

abbrev Read (M : Marks X D) (T : D.Test) (p : DepthProbe X T.base.unop) : Prop :=
  p.Reads (fun a => (M.ord a).on T)

def Probed (M : Marks X D) (T : D.Test) (p : DepthProbe X T.base.unop) : Prop :=
  ∃ l r : T ⟶ T, p.Assay (fun a => (M.ord a).on T)
    (coeff (baseMap l)).toRingHom (coeff (baseMap r)).toRingHom

theorem Probed.read (hp : M.Probed T p) : M.Read T p := by
  obtain ⟨_,_,h⟩ := hp
  exact h.toReads

theorem Probed.positive (hp : M.Probed T p) (law : M.Law) (c : M.Chart T) :
    M.Positive T := by
  obtain ⟨l,r,h⟩ := hp
  refine ⟨law,c,fun e => h.reflects (e T), ?_, ?_⟩
  · intro s I hi
    exact c.le_iff.mpr (h.maximal (I.map l) (I.map r) ((affD_le_iff ..).mp (hi T)))
  · intro s a ha P Q i j
    exact h.factorization ha (i l) (j r)

end OAI.NumberTheory.Langlands.FundamentalCurve.Marks
