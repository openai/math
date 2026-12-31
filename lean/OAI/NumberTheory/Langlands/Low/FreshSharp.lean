module

public import OAI.NumberTheory.Langlands.Low.Project
public import OAI.NumberTheory.Langlands.LowFlip
import OAI.NumberTheory.Langlands.Low.Opposite
import OAI.NumberTheory.Langlands.ThroughOp
import OAI.NumberTheory.Langlands.Depths.Burrow
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.CutsGap

/-!
Sharp passive projections after any sufficiently rich spectator,
and isomorphic relabeling.
-/

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac
open Depths Filter Topology MeasureTheory Set

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    (F : TFun N (FB C)) {d : ℝ} (hd : 0 < d) {X Y : N}


open Transverse

private def spread {B Z W : N} (e : IsoA B (W ⊗ₒ Z)) (X : N) :
    IsoA (X ⊗ₒ B) ((X ⊗ₒ W) ⊗ₒ Z) :=
  ((tLeft _).iso e).trans (tAssoc ..).symm

private theorem spread_cyl {B Z W : N} (e : IsoA B (W ⊗ₒ Z))
    {Q : PP N} (T : TensorPP Q.toRawPP) (p : Q.pred X) :
    Q.map (spread e X).hom (T.cyl B p) = T.cyl Z (T.cyl W p) := by
  apply (Q.iso (tAssoc ..)).injective
  change Q.map (tAssoc ..).hom _ = Q.map (tAssoc ..).hom _
  rw [← Q.map_seq, show (spread e X).hom = X ◁ₐ e.hom ≫ₐ (tAssoc ..).inv from rfl,
    Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid, T.cyl_assoc, T.cyl_iso]

private theorem ready (h : Strong (rank F)) (X Y : N) :
    ∃ W, rank F W = 1 ∧
      ∀ {B Z Y'}, rank F B = 1 → IsoA B (W ⊗ₒ Z) → IsoA (Y ⊗ₒ B) Y' →
      ∃ g : Mor (X ⊗ₒ B) Y', Projects (rank F) g (rank F Y') 0 := by
  obtain ⟨W,f,r,hf⟩ := h.project X Y
  refine ⟨W, r, ?_⟩
  intro B Z Y' b e j
  have z : rank F Z = 1 := by
    simpa only [(isRank F).iso e,(isRank F).tensor,r,one_mul] using b
  let k := (spread e Y).symm.trans j
  refine ⟨(spread e X).hom ≫ₐ f ▷ₐ Z ≫ₐ k.hom, ?_⟩
  rw [← (isRank F).iso j,(isRank F).tensor,b,mul_one,projects_iff_image]
  intro Q T L he p η hb
  rw [Q.map_seq, Q.map_seq, L.map_iso_hom, spread_cyl, ← T.cyl_map, he.cyl, z, mul_one,
    b, ← r]
  exact hf.image he hb

variable [StarTensor C] [wt : WindowTensor C] [ab : Abel C.op]

@[expose] public noncomputable def mount {B X' : N} (e : IsoA (X ⊗ₒ B) X')
    (p : Sb (eval F d X)) : Sb (eval F d X') :=
  ((eval F d).map e.hom).push ((port F hd).cyl B p)

include wt ab in
public theorem project_sub (h : Strong (rank F)) (X Y : N) :
    ∃ W, rank F W = 1 ∧
      ∀ {B Z X' Y'}, rank F B = 1 → IsoA B (W ⊗ₒ Z) →
      ∀ (e : IsoA (X ⊗ₒ B) X'), IsoA (Y ⊗ₒ B) Y' →
      ∃ g : Mor X' Y', ∀ d (hd : 0 < d) (p : Sb (eval F d X)) (t : ℝ),
        (len C).profile (((eval F d).map g).push (mount F hd e p)).obj t =
          min ((len C).profile (mount F hd e p).obj t) (rank F Y') := by
  obtain ⟨W,r,hW⟩ := ready F h X Y
  refine ⟨W,r,?_⟩
  intro B Z X' Y' b j e e'
  obtain ⟨f,hf⟩ := hW b j e'
  refine ⟨e.inv ≫ₐ f, fun d hd p t => ?_⟩
  rw [mount, ← Mor.seq_push, ← AF.map_seq, ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq]
  erw [push_profile _ ((eval F d).iso e).hom_monic]
  exact profile_project F hd b hf p t

open scoped WindowOp

private theorem mount_op {B X' : N} (e : IsoA (X ⊗ₒ B) X') (p : Sb (eval F d X)) :
    mount (flip F) hd (B := B.op) e.symm.op p.op = (mount F hd e p).op := by
  unfold mount
  erw [flip_cyl]
  let i := (eval F d).iso e
  erw [i.push_eq_pull,Sb.op_pull]
  rfl

include wt ab in
public theorem project_quot (h : Strong (fun X : N.op => rank F X.unop)) (X Y : N) :
    ∃ W, rank F W = 1 ∧
      ∀ {B Z X' Y'}, rank F B = 1 → IsoA B (W ⊗ₒ Z) →
      ∀ (e : IsoA (Y ⊗ₒ B) Y'), IsoA (X ⊗ₒ B) X' →
      ∃ g : Mor X' Y', ∀ d (hd : 0 < d) (p : Sb (eval F d Y)) (t : ℝ),
        (len C).profile ((eval F d).map g ≫ₐ (mount F hd e p).proj).range.obj t =
          min ((len C).profile (mount F hd e p).quot t) (rank F X') := by
  let : Abel C.op.op := inferInstanceAs (Abel C)
  obtain ⟨W,r,hW⟩ := project_sub (flip F) h Y.op X.op
  refine ⟨W.unop,r,?_⟩
  intro B Z X' Y' b j e e'
  obtain ⟨g,hg⟩ := hW (B := B.op) (Z := Z.op) b j.symm.op e.symm.op e'.symm.op
  refine ⟨g.unop, fun d hd p t => ?_⟩
  rw [← profile_op_push, ← profile_op_obj]
  erw [← mount_op]
  exact hg d hd p.op t

end OAI.NumberTheory.Langlands.Low
