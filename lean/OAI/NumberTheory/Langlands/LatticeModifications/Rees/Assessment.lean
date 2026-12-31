module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Rally
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Domination

/-!
# Static assessment seam

For a single unary shape, define a quote (enhanced functor to a priced target).
Need only sine-rank compatibility under the coefficient changes of a rally.
Comparison yields domination at every static corner in the opposite shape.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open DG _root_.CategoryTheory Limits

open Filter Topology

/-- Price assessment after a restriction or change of venue. -/
structure Assay (K : Shape) (C : DGCat.{0}) where
  D : DGCat.{0}
  [stable : Stable D]
  read : Enh (K ⤇ C) D
  price : Price D.triCat

attribute [instance] Assay.stable

def Assay.r {K : Shape} {C : DGCat.{0}} (A : Assay K C) (p : ℝ) (x : Diag K C) :=
  A.price.r p (A.read.ob x)

variable {K : Shape} {src dst : Turf} (e : Rally src dst)

/-- Compatibility under coefficient changes on a rally. -/
def Rally.Agree (A : Assay K src.D) (B : Assay K dst.D) : Prop :=
  ∃ U : Assay K e.part.D,
    (∀ p x, U.r p (e.stair.comp x) = A.r p x) ∧
    (∀ p y, Tendsto (fun i => U.r p ((e.spot i).comp y))
      e.route (𝓝 (B.r p (e.top.comp y))))

/-- Corner comparison via a common pre-object.
Exposes the comparisons inside-venue (against arbitrary prices),
not only endpoint comparisons against globally compatible prices. -/
def Rally.Keeps (x : Diag K src.D) (y : Diag K dst.D) : Prop :=
  ∃ w : Diag K e.pre.D, Nonempty (e.top.comp w ≅ y) ∧
    ∀ i (U : Assay K e.part.D),
      Dominated U.price (U.read.ob (e.stair.comp x))
        U.price (U.read.ob ((e.spot i).comp w))

namespace Rally
variable {e}
lemma Agree.limit {K : Shape} [e.route.NeBot]
    {A : Assay K src.D} {B : Assay K dst.D} (h : e.Agree A B)
    (x : Diag K src.D) (y : Diag K e.pre.D)
    (b : ∀ i (U : Assay K e.part.D),
      Dominated U.price (U.read.ob (e.stair.comp x))
        U.price (U.read.ob ((e.spot i).comp y))) :
    Dominated A.price (A.read.ob x) B.price (B.read.ob (e.top.comp y)) := by
  obtain ⟨U,he,ht⟩ := h
  refine Dominated.limit ?_ (fun p => ht p y)
    (Eventually.of_forall fun i => b i U)
  intro p
  change Tendsto (fun _ => U.r p _) _ _
  rw [he]
  exact tendsto_const_nhds


lemma Keeps.dom [e.route.NeBot] {x : Diag K src.D} {y : Diag K dst.D}
    (k : e.Keeps x y) (A : Assay K src.D) (B : Assay K dst.D)
    (h : e.Agree A B) :
    Dominated A.price (A.read.ob x) B.price (B.read.ob y) := by
  obtain ⟨w,⟨i⟩,v⟩ := k
  exact (h.limit _ _ v).trans (Dominated.iso (B.read.h.mapIso i))
end Rally

variable {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S] {r : Rack S}

/-- Conclusion of specialization at one pair of raw packs. -/
def Rally.Leads (F : r.Pack src.D) (G : r.Pack dst.D) : Prop :=
  ∀ x t, e.Keeps ((F.ob x).ob t) ((G.ob x).ob t)

/-- Specialization theorem for team data.
Hypotheses contain no prior acyclicity of any starting raw operation. -/
class RallyLaw : Prop where
  transfer {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S]
    {r : Rack S} {src dst : Turf} {e : Rally src dst}
    {J : Type} {f : J → r.trip ⥤ src.D.Obj} {g : J → r.Pack dst.D}
    (v : r.Valid) (s : e.Sound) (t : e.Team r f g) (j : J) :
    r.Possible (f j) ∧
    ∀ F, Nonempty ((r.glance _).obj F ≅ f j) → e.Leads F (g j)

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
