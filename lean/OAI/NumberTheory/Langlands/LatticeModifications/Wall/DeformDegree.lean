module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Savanna.Deform
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReedOrientation
public import OAI.NumberTheory.Langlands.AG.MorphismsBasic

/-! Same order as a meadow chart implies unit local degree. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Savanna

open Langlands

open Langlands.AG Space Mix

variable {G : Savanna} {ι : Type} [Fintype ι] {X : Space G.k}
variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k]
  [FlatAPI G.k] [Good (pt G.k)] [OpenSurjAPI G.k]
  [ChowPointAPI G.k] [LocalDegreeAPI G.k]

abbrev chartOp (μ : Op (G.meadow ι).toPt) (f : X ⟶ G.meadow ι) : Op X.toPt :=
  μ.thenAs (flatOp f) rfl

theorem unit_degree (line : BHomotopy G.anneal.toPt) {μ : Op (G.meadow ι).toPt}
    {d : ℤ} (hm : μ.Strong d)
    {f g : X ⟶ G.meadow ι} {x : pt G.k ⟶ X}
    (hf : x ≫ f = G.meadowOrigin _) (hg : x ≫ g = G.meadowOrigin _)
    (ho : OpenImm f) (ord : SameOrder f g) :
    IsolatedAt g x ∧
      localDegree g x ((chartOp μ f).eval (ptClass _))
        (μ.eval (ptClass _)) = 1 := by
  have : Mono f := ho.mono
  have := (G.meadow_affine ι).scheme
  have := (G.meadow_affine Unit).scheme
  have := ho.scheme
  have := ho.isPerfect G.p
  have : IsPerfect G.p (pt G.k) := ⟨fun _ => Function.bijective_id⟩
  have := (prod.isPullback X G.anneal).isPerfect G.p
  have := (prod.isPullback (G.meadow ι) G.anneal).isPerfect G.p
  have s := pb.isPullback (totalMap (mix f g)) (G.ahead ι)
  have := s.isPerfect G.p
  obtain ⟨_,_,line⟩ := line
  have := hm.rep.source
  have := line.rep.source
  have := ho.bsmooth.rep.source
  have : Good (prod X G.anneal) := param_good
  have : Good (prod (G.meadow ι) G.anneal) := param_good
  have : Good (Z f g) := BRep.of_good _ s
  have : Good (locus (site f g)) := (site_open f g).bsmooth.rep (.id_horiz _)
  obtain ⟨c,hc⟩ := total_degree (chartOp μ f) hm (mix f g)
    line.cyclic s (site_open f g) (toBridge_open hf hg)
  have go (i : pt G.k ⟶ G.anneal) (hi : i = G.meadowOrigin Unit ∨ i = G.right) :
      IsolatedAt (insertParam X i ≫ mix f g) x ∧
      localDegree (insertParam X i ≫ mix f g) x ((chartOp μ f).eval (ptClass _))
        (μ.eval (ptClass _)) = c :=
    hc i x (locus.lift (i ≫ path hf hg) (fun t =>
      Set.mem_iInter.mpr (near_end hf hg ord hi t))) rfl
  have t := (go _ (.inl rfl)).2
  erw [mix_left, chartOp, Op.thenAs_eval _ _ _ (.of_good _),
    localDegree_open ho _ ((pt_duality _).strong hm)] at t
  rw [t, ← mix_right f g]
  exact go _ (.inr rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Savanna

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground

open AG Space

def meadowOrigin (G : Ground) (ι : Type) : pt G.k ⟶ G.meadow ι :=
  G.savanna.meadowOrigin ι

abbrev SameOrder {G : Ground} {ι : Type} {X : Space G.k} (f g : X ⟶ G.meadow ι) : Prop :=
  Savanna.SameOrder (G := G.savanna) f g

variable {G : Ground} {ι : Type} [Fintype ι] {X : Space G.k}
variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k]
  [G.Basis] [FlatAPI G.k] [Good (pt G.k)] [OpenSurjAPI G.k]
  [ChowPointAPI G.k] [LocalDegreeAPI G.k]

theorem unit_degree {f g : X ⟶ G.meadow ι} {x : pt G.k ⟶ X}
    (hf : x ≫ f = G.meadowOrigin _) (hg : x ≫ g = G.meadowOrigin _)
    (ho : OpenImm f) (ord : SameOrder f g) :
    IsolatedAt g x ∧
      localDegree g x ((G.chartOp _ f).eval (ptClass _))
        ((G.meadowOp _).eval (ptClass _)) = 1 := by
  exact Savanna.unit_degree (G := G.savanna) ⟨_,_,G.meadow_homotopy Unit⟩
    (G.meadow_strong _) hf hg ho ord

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
