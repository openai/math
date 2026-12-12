module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Construct
public import OAI.NumberTheory.Transcendence.MixedTate.AV.ExtExp

/-!
# Universal vector extension input

* Existence.
* Characterization: universal iff the comparison is bijective.

For the characterization of groups we use the absolute lattice (no
markers), and for 1-motives the relative lattice of the total group;
recall `ExtExp` for the identification with the lifted Betti lattice.
The dR vector space is Lie of the universal vector extension. We give
corollaries including statements about the **rational** period lattice.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Module

namespace OAI.NumberTheory.Transcendence

/-- Universal vector extension results. -/
class UVETheory : Prop where
  exists_universal {k : Type} [Field k] {G : AGp (Sp k)}
      (h : G.Semi) (s : (Sp k).pt ℂ) :
    ∃ E : G.VecExt, E.Universal
  universal_iff {k : Type} [Field k] {G : AGp (Sp k)}
      (h : G.Semi) (s : (Sp k).pt ℂ) (E : G.VecExt) :
    E.Universal ↔ E.total.Balanced s
  exists_universal_one {k : Type} [Field k] (M : OneMotive k)
      (s : (Sp k).pt ℂ) :
    ∃ E : M.VecExt, E.Universal
  universal_one_iff {k : Type} [Field k] {M : OneMotive k}
      (s : (Sp k).pt ℂ) (E : M.VecExt) :
    E.Universal ↔ E.Balanced s

variable [UVETheory] {k : Type} [Field k]

namespace AGp

variable {G : AGp (Sp k)} {E : G.VecExt}

lemma Semi.exists_universal (h : G.Semi) (s : (Sp k).pt ℂ) :
    ∃ E : G.VecExt, E.Universal :=
  UVETheory.exists_universal h s

lemma AbVar.exists_universal (h : G.AbVar) (s : (Sp k).pt ℂ) :
    ∃ E : G.VecExt, E.Universal :=
  h.semi.exists_universal s

lemma VecExt.universal_iff_balanced (E : G.VecExt) (h : G.Semi) (s : (Sp k).pt ℂ) :
    E.Universal ↔ E.total.Balanced s :=
  UVETheory.universal_iff h s E

lemma VecExt.Universal.balanced (hE : E.Universal) (h : G.Semi) (s : (Sp k).pt ℂ) :
    E.total.Balanced s :=
  (E.universal_iff_balanced h s).mp hE

lemma IsTorus.nullExt_universal (h : G.IsTorus) (s : (Sp k).pt ℂ) [ExpTheory] :
    G.nullExt.Universal :=
  (G.nullExt.universal_iff_balanced h.semi s).mpr (h.balanced s)

namespace VecExt.Universal

variable [ExpTheory]

lemma finrank_lattice (hE : E.Universal) (h : G.Semi) (s : (Sp k).pt ℂ) :
    Module.finrank ℤ (G.lattice s) = E.total.dim := by
  rw [(E.liftZ s).finrank_eq, ← (hE.balanced h s).finrank, finrank_lie_eq]

lemma dim (hE : E.Universal) (h : G.SemiData) (s : (Sp k).pt ℂ) :
    E.total.dim = G.dim + h.A.dim := by rw [← hE.finrank_lattice h.semi s, h.dim_lattice]

lemma dim_av (hE : E.Universal) (h : G.AbVar) (s : (Sp k).pt ℂ) :
    E.total.dim = 2 * G.dim := by rw [← hE.finrank_lattice h.semi s, h.finrank_lattice_dim]

lemma lift_baseChangeQ (hE : E.Universal) (h : G.Semi) (s : (Sp k).pt ℂ) :
    IsBaseChange ℂ ((E.total.latticeQ s).subtype ∘ₗ (E.liftQ s).toLinearMap) := by
  have h₁ := (hE.balanced h s).isBaseChangeQ
  rw [baseChange_iff_finrank_span] at h₁ ⊢
  rw [(E.liftQ s).finrank_eq]
  rw [LinearMap.coe_comp, LinearEquiv.coe_coe, (E.liftQ s).surjective.range_comp]
  exact h₁

end VecExt.Universal
end AGp

namespace OneMotive

open AGp

lemma exists_universal (M : OneMotive k) (s : (Sp k).pt ℂ) :
    ∃ E : M.VecExt, E.Universal :=
  UVETheory.exists_universal_one M s

variable {M : OneMotive k} {E : M.VecExt}

lemma VecExt.universal_iff_balanced (E : M.VecExt) (s : (Sp k).pt ℂ) :
    E.Universal ↔ E.Balanced s :=
  UVETheory.universal_one_iff s E

lemma VecExt.Universal.balanced (h : E.Universal) (s : (Sp k).pt ℂ) :
    E.Balanced s :=
  (E.universal_iff_balanced s).mp h

lemma VecExt.Universal.dim [ExpTheory] (h : E.Universal) (s : (Sp k).pt ℂ) :
    E.total.dim = M.rank :=
  (h.balanced s).dim

end OneMotive

end OAI.NumberTheory.Transcendence
