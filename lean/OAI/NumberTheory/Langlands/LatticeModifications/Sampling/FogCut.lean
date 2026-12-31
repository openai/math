module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Accessible
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Altitude

/-! # Vanishing clause in accessibility -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Special O}
         {s : X.gd.Pixel} {d : ℕ}

/-- Closed locus of fully basic points, at a sufficiently high level. -/
def fullyBasic (X : Special O) : X.gd.Pixel where
  set := ptMap (X.map ≫ O.spBase) ⁻¹' S.fog O.level
  closed := (S.isClosed_fog _).preimage (continuous_ptMap _)
  stable := (S.stable_fog _).preimage (X.equivariant.map.trans O.equivariant_spBase.map)

/-- In a step closed locus, the next cut vanishes on the fully
basic points on closures of non-fully-basic points. -/
def Hasse.BasicCut (H : Hasse s d) : Prop :=
  ∀ i, i ≤ d → ∀ x ∈ (H.step i).set, x ∉ (fullyBasic X).set →
    closure {x} ∩ (fullyBasic X).set ⊆ (H.step (i+1)).set

lemma fullyBasic_compact (hh : S.Altitude O.level)
    {t : X.gd.Pixel} (ht : t ≤ fullyBasic X) : CompactSupport t := by
  obtain ⟨a,h⟩ := hh.clear
  rintro A _ v y hy x hx
  exact (h v x (fun P => hx ▸ GD.Pixel.le_iff.mp ht (hy P))).imp fun _ => And.left

lemma root_fullyBasic {A : R.Alg} (x : RootPt X A) (P) :
    point x.pt P ∈ (fullyBasic X).set := by
  change point (X.base.app x.pt) P ∈ S.fog _
  rw [← x.low]
  exact S.mem_fog _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
