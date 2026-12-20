module

public import OAI.NumberTheory.ShaAV.SF.Arch.DescentData
public import OAI.NumberTheory.ShaAV.SF.Arch.Offset

/- Modified from ShaFiniteness.Arch.DescentStep; see also credits in ShaFiniteness. -/

/-!
# One-step closure in descent
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Pas Jets Stage Obj OAI.NumberTheory.HeckeWeil.AR ParamV

variable {u : ParamV} {D : ActDataV u} {S : Square D.script}

lemma Arch.FrameV.Valid.auto {d : ℕ} [NeZero d] {F : Arch.FrameV D d} {c : ℝ}
    (h : F.Valid c) (t : Tape S) [t.Register]
    {I : Set ℕ} {g : u.Grid d → Gate} (hg : ∀ q, (g q).On I) :
    t.Auto I (F.test g) := by
  let H : Subgroup Gate :=
    { carrier := {g | g.On I}
      mul_mem' := fun ha hb => Gate.On.mul ha hb
      one_mem' := Gate.on_one _
      inv_mem' := fun ha => Gate.On.inv ha }
  have he := h.eligible (H := H) hg
  exact ⟨h.test_good g, he.supp, he.act t⟩

variable (t : Tape S) [t.Register]
  (J : ArchKitV D.arena) {s : ℝ} (W : WorkshopV D s)
  {M : Type} (l : LayoutV u M)
  (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim)

lemma Jets.WorkshopV.testO_auto : t.Auto l.bits (W.testO J l i β axis) := by
  rw [WorkshopV.testO_eq]
  exact (W.frameO_valid J i axis).auto t (fun _ => l.shift_on _)

namespace Arch

variable [FlagTheory.{1}]

omit [t.Register] in
lemma isometry_TV : Isometry (TV t J W l i β axis) := isometry_warp _

lemma T_flagV :
    TV t J W l i β axis ((blocksV t W).flag (fullV u)) = (blocksV t W).flag (fullV u) :=
  (W.testO_tri J l i β axis).offset (W.testO_good ..).rat t (rowsV u)

lemma cap_stepV {a b : ℝ} {z : F t.Cut} (h : InCap a b z) :
    InCap a b (stepV t J W l i β axis z) := by
  refine Blocks.cap_step _ _ _ (warp_mono _) ?_ h
  intro c
  exact (warp_shift ..).trans (congrArg (shift · c) (T_flagV ..))

lemma simpleOn_stepV (U : Set t.Cut) (base : IsBasisLattice U)
    (hb : ∀ k, (blocksV t W).block k ∈ U)
    (hT : Set.MapsTo (t.act (W.testO J l i β axis)).map U U)
    {z : F t.Cut} (hz : SimpleOn U z) :
    SimpleOn U (stepV t J W l i β axis z) := by
  refine Blocks.simpleOn_step _ base hb _ (fun x h => ?_) hz
  exact h.warp hT

variable {t W} {m : Meter (F t.Cut)} {z : F t.Cut}

lemma Clean.fitsV {T₀} (h : Clean t m W.port T₀ z) :
    (blocksV t W).Fits z :=
  fun r => ((h.fresh r).sub hpSnd).split (bucket _ _)

lemma Symmetric.fitsV {I} (h : Symmetric t I z) :
    (blocksV t W).Fits z :=
  fun r => (t.blocks_split ..).mpr fun _ =>
    h.pure (Op.good_block ..) (Op.cost_block ..).le (Op.pure_block ..) r

lemma Candidate.after_stepV (h : Candidate t m W.port z) :
    Candidate t m W.port (stepV t J W l i β axis z) := by
  obtain ⟨I,hI⟩ := h.recipe
  let I' := I ∪ l.bits
  have recp : SimpleOn {U | t.Recipe m I' U} (stepV t J W l i β axis z) := by
    refine simpleOn_stepV t J W l i β axis _ (Tape.basis_recipe ..)
      (fun _ => Tape.Recipe.proj (Op.good_block ..) (Op.pure_block ..) (Op.block_idem ..))
      (fun _ hx => Tape.Recipe.map ((W.testO_auto t J l i β axis).mono ?_) hx)
      ⟨h.simple, fun r => (hI r).mono ?_⟩
    · exact Finset.coe_subset.mpr Finset.subset_union_right
    · exact Finset.coe_subset.mpr Finset.subset_union_left
  refine ⟨recp.simple, cap_stepV t J W l i β axis h.cap, ⟨I', recp.mem⟩, ?_⟩
  obtain ⟨B,u,hB,hu⟩ := h.spare
  refine ⟨B,u,hB,fun q hq => ?_⟩
  obtain ⟨ho,hf⟩ := hu q hq
  refine ⟨ho, (simpleOn_stepV t J W l i β axis _ (t.basis_fresh q) ?_
    (fun _ hx => Tape.Fresh.map hx (W.testO_good ..).rat (W.testO_onPort ..) ho)
    ⟨h.simple, hf⟩).mem⟩
  intro k
  unfold blocksV
  rw [t.blocks_block, ← Hom.map_top]
  exact Tape.Fresh.top.map (Op.rat_block ..) (.block ..) (ho.sub_right hpSnd)

end Arch
end OAI.NumberTheory.ShaFiniteness
