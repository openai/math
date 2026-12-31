module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope.Flag
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.Bipro

/-! Unroll a stack to the consecutive biproduct, naturally. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Scope

open PIT

variable [Serre.Available.{0}] {I : Type} {g : Fog I}
variable {A : Type} [GeneralizedBooleanAlgebra A]
  {μ : A → ℝ} {Ω : A} (s : Scope μ Ω)
variable (X : ∀ i, g.C i)

abbrev block (t : s.R.T) (i : I) := bipro fun _ : s.R.M t => X i

def blockSeam (t) :
    g.fuse.Seam (s.block X t) (bipro fun _ : s.R.M t => g.fuse.obj X) :=
  Fuse.Seam.bp fun _ => g.fuse.link X

abbrev quilt := (s.cloth g).air.obj fun t => g.fuse.obj (s.block X t)

def unroll : IsoA (s.stack (g.fuse.obj X)) (s.quilt X) where
  hom := (s.cloth g).air.map fun t => (s.blockSeam X t).iso.inv
  inv := (s.cloth g).air.map fun t => (s.blockSeam X t).iso.hom
  hom_inv := by rw [← Fuse.map_seq]; simp only [IsoA.inv_hom, Fuse.map_aid]
  inv_hom := by rw [← Fuse.map_seq]; simp only [IsoA.hom_inv, Fuse.map_aid]

variable {X} {Y : ∀ i, g.C i}

lemma unroll_panel (S : ∀ t i, s.R.M t → Sb (X i)) :
    (s.unroll X).hom.push (s.foil fun t m => g.fuse.cut fun i => S t i m) =
      (s.glow g).fuse.cut fun y => Sb.prodPi (S y.1 y.2) := by
  refine Eq.trans ?_ ((s.cloth g).cut (s.block X) fun t i => Sb.prodPi (S t i))
  simp only [unroll, foil, ← Fuse.cut_push]
  refine congrArg _ (funext fun t => ?_)
  have e : (s.blockSeam X t).Cut (fun i => Sb.prodPi (S t i))
      (Sb.prodPi fun m => g.fuse.cut fun i => S t i m) :=
    Fuse.Seam.cut_prodPi _ fun _ => g.fuse.cut_cut _
  unfold Fuse.Seam.Cut Fuse.Seam.cut at e
  rw [← e, ← Mor.seq_push, IsoA.hom_inv]
  simp

lemma unroll_arrow (f : ∀ i, Mor (X i) (Y i)) :
    s.send (g.fuse.map f) ≫ₐ (s.unroll Y).hom =
      (s.unroll X).hom ≫ₐ ((s.glow g).fuse.map fun y => bipro.map fun _ : s.R.M y.1 => f y.2) := by
  refine Eq.trans ?_ <| congrArg (_ ≫ₐ ·) <|
    (s.cloth g).map (s.block X) (s.block Y) fun _ i => bipro.map fun _ => f i
  simp only [send, unroll, ← Fuse.map_seq]
  refine congrArg _ (funext fun t => ?_)
  have e : (s.blockSeam X t).Arrow (s.blockSeam Y t)
      (fun i => bipro.map fun _ => f i) (bipro.map fun _ => g.fuse.map f) :=
    Fuse.Seam.arrow_bp_map _ _ fun _ => g.fuse.arrow_map _
  unfold Fuse.Seam.Arrow Fuse.Seam.map at e
  rw [← e]
  simp

end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
