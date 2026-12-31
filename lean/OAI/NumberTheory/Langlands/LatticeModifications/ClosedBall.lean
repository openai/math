module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tube
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.LatticeModifications.Distance
import OAI.NumberTheory.Langlands.AG.BivTuple

/-! Bounded marked pieces are proper via properness of bounded balls. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space latSpace

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) (a : ℕ)

private def unpack :
    (ball p k n E a).space ≅ pi (fun _ : E => (lat.fringe p k n a).space) where
  hom :=
    { app := fun x i => ⟨x.val i, Within.apply x.property i⟩
      naturality := fun _ _ => rfl }
  inv :=
    { app := fun x => ⟨fun i => (x i).val, Within.pi (fun i => (x i).property)⟩
      naturality := fun _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma ball_proper [Finite E] [BM (Space k)] [ChowModelAPI k] [Biv (Space k)] [FringeLaw p k n] :
    BProper (ball p k n E a).space.toPt := by
  have : Good (lat.fringe p k n a).space := by
    obtain ⟨q, _, _, _, W, _, ⟨e⟩⟩ := FringeLaw.pqp (p := p) (k := k) (n := n) a
    exact (BProper.iso e.hom).rep.source
  have h := (FringeLaw.uc (p := p) (k := k) (n := n) a).bproper (.of_good _)
  exact (BProper.iso (unpack p k n E a).hom).comp
    ((BProper.pi_map fun _ => h).base (center_pb _))

variable {n E} (σ : Equiv.Perm E) (w : List (Step n E))

lemma bounded_proper [Finite E] [BM (Space k)] [ChowModelAPI k] [Biv (Space k)] [FringeLaw p k n]
    (hw : BProper (chain.src p k w)) :
    BProper (bounded p k σ w a).toPt := by
  let B := ball p k n E a
  let C := chain.src p k w
  let b := B.ι ≫ F p k n 1 σ
  let L := pb.fst C b ≫ chain.tgt p k w
  let M := pb.snd C b ≫ B.ι
  let D := tube L M 0
  have h : ClosedImm D.ι := by
    have : PerfectLocal p (pb C b) := by unfold C b B; infer_instance
    refine tube_closed _ ?_
    rintro A _ ⟨⟨x, y, hy⟩, e⟩
    change x.src = (F p k n 1 σ).app y at e
    change Within _ _ _ at hy
    change Commens x.tgt y
    apply (chain.near x).commens.symm.trans
    rw [e]
    have h := hy.map (shrinkHom_F (σ := σ) (d := 1))
    rw [F_std] at h
    exact h.commens.trans hy.commens.symm
  suffices Nonempty (bounded p k σ w a ≅ D.space) from
    (BProper.iso this.some.hom).comp (h.bproper.comp
      ((hw.base (pb.isPullback C b)).comp (ball_proper ..)))
  let i : bounded p k σ w a ⟶ D.space :=
    { app := fun z =>
        ⟨⟨⟨z.1.1, z.1.1.tgt, z.2⟩, (marked.isMarked z.1).equation⟩, Within.refl ..⟩
      naturality := fun _ _ => rfl }
  suffices IsIso i from ⟨asIso i⟩
  rw [Space.isIso_iff_bijective]
  intro A
  constructor
  · exact fun x y e => Subtype.ext (Subtype.ext (congrArg (fun z : D.space A => z.1.1.1) e))
  · rintro ⟨⟨⟨x, y, hy⟩, e⟩, hxy⟩
    have : x.tgt = y := Within.zero.mp hxy
    subst y
    exact ⟨⟨⟨x, ⟨e, Within.commens hy⟩⟩, hy⟩, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications

