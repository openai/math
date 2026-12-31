module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Column
public import OAI.NumberTheory.Langlands.LatticeModifications.J.Factor
import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong
import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws

/-! Passage through return and the point normalization -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
open AG Space uBranch

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
  {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)} {Y : Space k}
  [JetOrientation p k n E] [JetOrientationLaws p k n E]

lemma carry_degree (σ : Equiv.Perm E) (l : ℕ) {α : Op (source p w Y)}
    {i} (h : α.HasDegree i) :
    (carry σ l α).HasDegree (i - jetDim n E l) := by
  rw [sub_eq_add_neg]
  exact (h.base _).thenAs ((returnLeg.strong_orientDrop ..).degree.base _) _

variable [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
  [DropHomotopy p k n E]

lemma tally_carry [Good (pt k)] (σ : Equiv.Perm E) (l : ℕ) (py : BProper Y.toPt)
    (α : Op (source p w Y)) :
    tally p σ w l Y (carry σ l α) = scalar α := by
  let F := latSpace.F p k n 1 σ
  let z := latSpace.stdHom p k n E
  let c := pb.snd (chain.src p k w) F
  let b := bare (k := k) p σ w l
  let φ := dropOrient (k := k) p σ w l
  have v : Vent z c b φ := vent
  have e : z ≫ F = z := Space.hom_ext fun _ _ => latSpace.F_std (σ := σ) ..
  have s := extra (pb.isPullback (chain.src p k w) F) Y
  have h : BProper (source p w Y) := (auxiliary py _).comp (chain.src_proper ..)
  have step := (α.base s).post_thenAs φ (auxiliary py _) v.proper.rep v.rep
    (prod.map_fst_pb _ Y) rfl v.over (d := host p σ w l Y) rfl rfl
  change number (Vent.mass z c φ ((carry σ l α).post (f := b) prod.fst rfl)) =
      number (A.pull z (sumOut α))
  change _ = ((carry σ l α).post prod.fst rfl) at step
  rw [← step, passed v, sumOut_post v.proper (auxiliary py _), sumOut_base h, ← A.pull_comp, e]

private lemma charged {L C X D : Space k} {c : C ⟶ L} {b : X ⟶ L} {z : pt k ⟶ L}
    {f : X ⟶ C} {φ : Op f}
    (h : Vent z c b φ)
    {g : D ⟶ X} {k₀ : D ⟶ pt k ×ₛ L} {β : Op k₀}
    {r : ℚ}
    (s : IsPullback (𝟙 D) (g ≫ b) k₀ (into _))
    (bg : BProper g)
    (fee : HasFiberMass z c φ g β r) :
    Vent.mass z c φ ((β.base s).post g (f := b) rfl) = r • Op.unit _ := by
  have p := pb.isPullback c z
  have q := pb.isPullback f (pb.fst c z)
  have w := Vent.top_square p q h.over
  have t := pb.isPullback g (pb.fst f (pb.fst c z))
  have u := t.paste_vert w
  obtain ⟨α,a,y⟩ := fee p q t (u.paste_horiz s)
  refine (h.mass_eq p q ?_).trans y
  rw [Op.post_base _ bg h.top w t rfl u, Op.base_base]
  exact a

variable [MarkerOrientation p k n E] {a t l : ℕ} {x : pt k ⟶ marked p k σ w}

omit [JetOrientation p k n E] [JetOrientationLaws p k n E] [ChainOrientation p k n E]
  [ChainOrientationLaws p k n E] [DropHomotopy p k n E] in
lemma bead_degree [MarkerOrientationLaws p k n E] (r : MarkRange w a t l)
    (hx : marked.MapsBounded x a) :
    (bead t l x).HasDegree (-jetDim n E l : ℤ) :=
  Op.mem_graded.mp (Submodule.smul_mem _ _
    (Op.mem_graded.mpr ((returnSeed_strong r hx).degree.post _)))

variable [MarkerProper p k n E] [MarkerIntegralAPI p k n E]
  [Finite E] [J.Valid p k n σ]

lemma bead_mass (r : MarkRange w a t l) (hx : marked.MapsBounded x a) :
    Vent.mass (latSpace.stdHom ..) (pb.snd ..) (dropOrient p σ w l)
      (bead t l x) = Op.unit _ := by
  have e : amount t l x = (J.levelIndex p k n σ t : ℚ) • Op.unit _ :=
    charged vent (squash _) (homecoming r hx) (MarkerIntegralAPI.point r hx)
  rw [bead,map_smul]
  change _ • amount t l x = _
  rw [e,inv_smul_smul₀]
  exact_mod_cast J.levelIndex_ne p k n σ t

set_option backward.isDefEq.respectTransparency.types false in
lemma peg_top [MarkerOrientationLaws p k n E]
    [Good (pt k)] [CycleAPI k]
    (py : BProper Y.toPt) {α} (h : Peg p σ w l Y α) :
    α.HasDegree (-jetDim n E l : ℤ) ∧ tally p σ w l Y α = 1 := by
  obtain ⟨_,t,x,y,r,hx,rfl⟩ := h
  refine ⟨(bead_degree r hx).post _, ?_⟩
  have b : BRep (bare (k := k) p σ w l) := vent.top
  unfold tally peg
  rw [LinearMap.comp_apply,LinearMap.comp_apply,Op.postₗ_apply,
    Op.post_post (bead t l x) (pinProper py y _) (auxiliary py _) b _ _ rfl]
  erw [Op.post_id _ b, bead_mass r hx]
  exact number_one

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
