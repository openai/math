module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.CurveUnary
public import OAI.NumberTheory.Langlands.FundamentalCurve.CalibrationSpectrum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

open Sites TopologicalSpace
open scoped CompactlySupported

variable {W k : Type} [Field k] {P : Pool W}
variable {G : Ground} {A : Arena G}
variable {M : Type} {m : M → Model k P}
variable (B : Stage m) (i : M) (s : Scores A (m i).R)

local notation "J" => B.umarks i s
local notation "X" => B.origin

/-- Meromorphic evaluation in the rational operator ring: after clearing
denominators, ordinary chart reading. -/
def Reads (K : Compacts G.Pt) (z : ((J).patch K).sections X) (r : (m i).R) : Prop :=
  ∀ d y : B.Chart, algebraMap _ _ d * z = algebraMap _ _ y →
    B.read i d * r = B.read i y

/-- Identification of signed orders on a clopen compact set. -/
structure Signs : Prop where
  localization {K : Compacts G.Pt} : IsOpen (K : Set G.Pt) →
    ∃ d : B.Chart, IsUnit (B.read i d) ∧
      ((J).patch K).on X = PrimeSpectrum.basicOpen d
  reads {K : Compacts G.Pt} : IsOpen (K : Set G.Pt) →
    ∀ z, ∃! r, B.Reads i s K z r
  rat {K : Compacts G.Pt} {z r} : IsOpen (K : Set G.Pt) → B.Reads i s K z r → s.rat r
  mem {K : Compacts G.Pt} {z r} {f : C_c(G.Pt, ℝ)} : tsupport f ⊆ (K : Set G.Pt) → IsOpen (K : Set G.Pt) →
    B.Reads i s K z r →
    (z ∈ ((J).frac K f).on X ↔ ∃ δ : ℝ, δ > 0 ∧ ∀ p ∈ K, ((f p + δ : ℝ) : EReal) ≤ s.depth (A.inc p) r)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

/-! Explicit closed points theorem. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open Sites Display TopologicalSpace

variable {k : Type} [CommRing k] {G : Ground} {D : Display k}
variable [ContinuousConstSMul G.Z G.Pt] [G.Places] [G.OrbitRules]

/-- Classification of closed points in minimal invariant closed subsets
(`fc:stack:closed`). Use open complements throughout. Topology on the
compact orbits is the subspace topology. -/
structure ClosedPoints (M : Marks G.Pt D) (T : G.Z → DisplayMap D D) : Prop where
  minimal (U) : MinimalInvariant T U ↔ ∃! v, U = M.patch (G.cell v)
  point (x) : IsCoatom (M.patch {x})
  equivariant (x z) : (M.patch {x}).restrict (T z⁻¹) = M.patch {z • x}
  member (v x) : M.patch (G.cell v) ≤ M.patch {x} ↔ x ∈ G.cell v
  disjoint (x y) : x ≠ y → M.patch {x} ⊔ M.patch {y} = ⊤
  union (v X q) :
    q ∉ (M.patch (G.cell v)).on X ↔ ∃ x ∈ G.cell v, q ∉ (M.patch {x}).on X
  all_points (v U) : IsCoatom U → M.patch (G.cell v) ≤ U →
    ∃ x ∈ G.cell v, U = M.patch {x}
  topology (v C) (sub : C ⊆ (G.cell v : Set G.Pt)) :
    IsClosed C ↔ ∃ U, C = {x | x ∈ G.cell v ∧ U ≤ M.patch {x}}

variable {M : Marks G.Pt D} {T : G.Z → DisplayMap D D}

theorem Spectrum.closedPoints (h : M.Spectrum T) : M.ClosedPoints T where
  minimal U := by
    rw [h.minimal_iff]
    refine ⟨?_,ExistsUnique.exists⟩
    rintro ⟨v,rfl⟩
    obtain ⟨x,hx⟩ := G.cell_nonempty v
    refine ⟨v,rfl, ?_⟩
    intro w hw
    have : G.place x = w := (h.patches.mp hw.ge) hx
    exact this.symm.trans hx
  point := h.point_coatom
  equivariant := h.patch_turn_singleton
  member _ _ := h.le_point
  disjoint x y ne := by
    apply (h.point_coatom x).2
    refine lt_of_le_not_ge le_sup_left (fun bad => ne ?_)
    exact h.le_point.mp (le_sup_right.trans bad)
  union v X q := by
    rw [h.union]
    simp
  all_points _ _ := h.coatom_point
  topology v C s := by
    let : T2Space G.Pt := Ground.OrbitRules.t2
    constructor
    · intro k
      let K : Compacts G.Pt := ⟨C, (G.cell v).isCompact.of_isClosed_subset k s⟩
      refine ⟨M.patch K,Set.ext (fun x => ?_)⟩
      rw [Set.mem_ofPred_eq,h.le_point]
      exact ⟨fun hx => ⟨s hx,hx⟩,And.right⟩
    · rintro ⟨U,rfl⟩
      obtain ⟨K,e⟩ := h.upper (le_sup_left (a := M.patch (G.cell v)) (b := U))
      have hx (x) : x ∈ G.cell v ∧ U ≤ M.patch {x} ↔ x ∈ K := by
        rw [← h.le_point,← sup_le_iff,← e,h.le_point]
      simp only [hx]
      exact K.isCompact.isClosed

end OAI.NumberTheory.Langlands.FundamentalCurve.Marks
