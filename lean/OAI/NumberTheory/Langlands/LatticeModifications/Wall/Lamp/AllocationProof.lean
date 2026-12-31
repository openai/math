module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Allocation
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.GlowAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.PointMarkerAPI.PointLift
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Echo
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.LitProof

/-!
# Which translates are counted?
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Plaques MulOpposite

namespace Lamp

theorem allocationLaw (R : Roster) [ReelBase R] [Subsingleton R.I] [GlowAPI R] [R.Valid]
    [MarkerAPI R.p R.k R.n R.E] [PointMarkerAPI R.p R.k R.n R.E]
    [∀ S : Shape R, S.SirenLaw] [∀ S : Shape R, S.EchoLaw] [∀ S : Shape R, S.RoadAPI] :
    AllocationLaw R where
  named h i _ _ b := h.named_exists_iff i b
  name := by intros; exact Eon.Valid.lamp_name _ _ ‹_›
  coset := by
    intro S D a q h i V le c coin A _ hA b d z j hj u
    have := hA.nontrivial
    obtain ⟨n,dj⟩ := hj
    rw [Eon.Valid.partMark, Set.mem_ofPred, mul_inv_rev, mul_smul, op_mul, mul_smul]
    constructor
    · rintro ⟨n',dju⟩
      have um : u⁻¹ ∈ R.keystone q.t :=
        ((h.detector i).change hA _ _ _ _ n n').mp rfl
      by_contra hu
      exact Set.disjoint_left.1 (D.plaques.extend_independent
        (D.plaques.sub coin.small) coin.indep _ ⟨R.keystone_border a q.t
          ((R.keystone _).inv_mem_iff.mp um), hu⟩) dj dju
    · intro uv
      refine ⟨n.keystone ((R.keystone _).inv_mem (le uv)), ?_⟩
      rw [← Set.mem_preimage, D.plaques.extend_fixed coin.fixed _ uv]
      exact dj
  picked := by
    intro S D a q h i V le c coin K _ _ _ _ b d z δ
    let U := R.keystone q.t
    have uc := R.isCO_keystone q.t
    have pay := coin.pay (patrol ..) uc le
    let x : D.Dye Unit := .one δ (flood U c)
    have ok : x.Ok U (R.border a) := ⟨fun e => absurd (Subsingleton.elim ..) e, fun _ => pay,
      by dsimp [x, Setting.Dye.one]; rw [Set.iUnion_const]; exact pay⟩
    have sh := GlowAPI.shines h i ok.clear
    let p := h.part i c δ
    have key (j : R.JAll) (n : h.Named i (j⁻¹ • b) z) :
        palette.Picked (p.pick b.inspector d) z () ↔
          h.sector i (point z ⊥) = δ ∧ op j • d ∈ flood U (D.plaques.extend c) := by
      have e := sh (Field.toIsField K) _ _ n (op j • d) () ⊥
      rw [Badge.smul_inspector, Scan.shift, ← mul_smul, ← op_mul,
        mul_inv_cancel, op_one, one_smul, ← n.sector] at e
      rw [← D.plaques.extend_flood uc.isCompact c]
      exact e
    constructor
    · intro pick
      obtain ⟨j,n⟩ := h.lamp_named_surj b z ((p.base b.inspector d).symm.trans pick.over)
      obtain ⟨s,u,hu,du⟩ := (key j⁻¹ (by rw [inv_inv]; exact n)).mp pick
      refine ⟨⟨j⁻¹ * u, ?_, ?_⟩,s⟩
      · rw [mul_inv_rev, inv_inv, mul_smul]
        exact n.keystone (U.inv_mem hu)
      · rw [op_mul,mul_smul]
        exact du
    · rintro ⟨⟨j,n,dj⟩,s⟩
      exact (key j n).mpr ⟨s, subset_flood _ _ dj⟩

end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
