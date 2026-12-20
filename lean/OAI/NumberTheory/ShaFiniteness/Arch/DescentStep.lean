module

public import OAI.NumberTheory.ShaFiniteness.Arch.DescentData
public import OAI.NumberTheory.ShaFiniteness.Arch.Offset

/-!
# One-step closure in descent
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC NSA Pas Jets Stage Obj OAI.NumberTheory.HeckeWeil.AR Param

variable {u : Param} {E : Geo} {D : ActData E u} {S : Square D.script}

lemma Arch.Frame.Valid.auto {d : ℕ} [NeZero d] {F : Arch.Frame D d} {c : ℝ}
    (h : F.Valid c) (t : Tape S) [t.Register]
    {I : Set ℕ} {g : Grid d → Gate} (hg : ∀ q, (g q).On I) :
    t.Auto I (F.test g) := by
  let H : Subgroup Gate :=
    { carrier := {g | g.On I}
      mul_mem' := fun ha hb => Gate.On.mul ha hb
      one_mem' := Gate.on_one _
      inv_mem' := fun ha => Gate.On.inv ha }
  have he := h.eligible (H := H) hg
  exact ⟨h.test_good g, he.supp, he.act t⟩

variable (t : Tape S) [t.Register]
  (J : ArchKit D.arena) {s : ℝ} (W : Workshop D s)
  {M : Type} (l : Layout u M)
  (i : Fin u.cap) (β : M → ℤ)

lemma Jets.Workshop.testO_auto : t.Auto l.bits (W.testO J l i β) := by
  rw [Workshop.testO_eq]
  exact (W.frameO_valid J i).auto t (fun _ => l.shift_on _)

namespace Arch

variable [FlagTheory.{1}]

omit [t.Register] in
lemma isometry_T : Isometry (T t J W l i β) := isometry_warp _

lemma T_flag :
    T t J W l i β ((blocks t W).flag (full u)) = (blocks t W).flag (full u) :=
  (W.testO_tri J l i β).offset (W.testO_good ..).rat t (rows u)

lemma cap_step {a b : ℝ} {z : F t.Cut} (h : InCap a b z) :
    InCap a b (step t J W l i β z) := by
  refine Blocks.cap_step _ _ _ (warp_mono _) ?_ h
  intro c
  exact (warp_shift ..).trans (congrArg (shift · c) (T_flag ..))

lemma simpleOn_step (U : Set t.Cut) (base : IsBasisLattice U)
    (hb : ∀ k, (blocks t W).block k ∈ U)
    (hT : Set.MapsTo (t.act (W.testO J l i β)).map U U)
    {z : F t.Cut} (hz : SimpleOn U z) :
    SimpleOn U (step t J W l i β z) := by
  refine Blocks.simpleOn_step _ base hb _ (fun x h => ?_) hz
  exact h.warp hT

variable {t W} {m : Meter (F t.Cut)} {z : F t.Cut}

lemma Clean.fits {T₀} (h : Clean t m W.port T₀ z) :
    (blocks t W).Fits z :=
  fun r => ((h.fresh r).sub hpSnd).split (bucket _ _)

lemma Symmetric.fits {I} (h : Symmetric t I z) :
    (blocks t W).Fits z :=
  fun r => (t.blocks_split ..).mpr fun _ =>
    h.pure (Op.good_block ..) (Op.cost_block ..).le (Op.pure_block ..) r

lemma Candidate.after_step (h : Candidate t m W.port z) :
    Candidate t m W.port (step t J W l i β z) := by
  obtain ⟨I,hI⟩ := h.recipe
  let I' := I ∪ l.bits
  have recp : SimpleOn {U | t.Recipe m I' U} (step t J W l i β z) := by
    refine simpleOn_step t J W l i β _ (Tape.basis_recipe ..)
      (fun _ => Tape.Recipe.proj (Op.good_block ..) (Op.pure_block ..) (Op.block_idem ..))
      (fun _ hx => Tape.Recipe.map ((W.testO_auto t J l i β).mono ?_) hx)
      ⟨h.simple, fun r => (hI r).mono ?_⟩
    · exact Finset.coe_subset.mpr Finset.subset_union_right
    · exact Finset.coe_subset.mpr Finset.subset_union_left
  refine ⟨recp.simple, cap_step t J W l i β h.cap, ⟨I', recp.mem⟩, ?_⟩
  obtain ⟨B,u,hB,hu⟩ := h.spare
  refine ⟨B,u,hB,fun q hq => ?_⟩
  obtain ⟨ho,hf⟩ := hu q hq
  refine ⟨ho, (simpleOn_step t J W l i β _ (t.basis_fresh q) ?_
    (fun _ hx => Tape.Fresh.map hx (W.testO_good ..).rat (W.testO_onPort ..) ho)
    ⟨h.simple, hf⟩).mem⟩
  intro k
  unfold blocks
  rw [t.blocks_block, ← Hom.map_top]
  exact Tape.Fresh.top.map (Op.rat_block ..) (.block ..) (ho.sub_right hpSnd)

end Arch
end OAI.NumberTheory.ShaFiniteness
