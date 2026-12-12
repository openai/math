module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Statement
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.PulseSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.CellSpec
public import OAI.NumberTheory.Transcendence.MixedTate.OneGeometric
public import OAI.NumberTheory.Transcendence.MixedTate.MT.API
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.Hodge.Radial
import OAI.NumberTheory.Transcendence.MixedTate.Jets.ResultTwist
import OAI.NumberTheory.Transcendence.Exponential.Fields.PeriodPoint

/-!
# Inverse jets theorem

Assemble. The transferred jet in AV de Rham coordinates is rational
by the theta jet formula. Thus period jumps move the jet. All
algebraic elements of the group occur as jumps by genericity. For
genericity over FT use the joint group with any mixed Tate system:
even in the kernel over it we can approximate the whole MT group up
to scalars. See `Groups.Hodge.Radial`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Groups MumfordTate Matrix AlgebraicGeometry Exponential.Siegel

variable {g : ℕ}
variable {A : AGp (Sp qbar)} {b : A.Frame (Idx g)} {X : HSys (Idx g)}

variable [RealizationTheory]

lemma mt_eq [Domains] (hx : b.Model X) {τ} (h : IsSiegel τ) (hj : b.mark.J = C τ) :
    X.mt id = symMT τ := by
  have eq (t : HT) : X.T t = symH τ t⁻¹ := Units.ext (by
    rw [hx.rotation,hj,Domains.symH_val h]
    simp only [hMatrix, Prod.fst_inv, Prod.snd_inv, Units.val_inv_eq_inv_val])
  have m := Domains.sym_mt h
  apply le_antisymm
  · exact X.mt_minimal id m.qred.closed m.qred.rational
      (fun _ => by rw [eq]; exact m.mem _)
  · refine (zSubgroupClosureOver_le_iff (X.zClosed_mt _) (X.definedOver_mt _)).mpr
      (Set.range_subset_iff.mpr fun t => ?_)
    rw [← inv_inv t,← eq]
    exact X.T_mem_mt id _

lemma radial_approx (hx : b.Model X)
    {m : Type} [DecidableEq m] [Fintype m] (p : TMatrix m) (t : HT) :
    ∃ c : ℂˣ, ∃ s, X.T t = c • X.T s ∧ p.toSys.T s = 1 := by
  obtain ⟨z,hz⟩ : ∃ z : ℂˣ, z^2 = t.1 * t.2 := by
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (t.1 * t.2).val (by norm_num : 0 < 2)
    have ne : z ≠ 0 := by rintro rfl; simp at hz
    exact ⟨Units.mk0 z ne,Units.ext (by simpa only [Units.val_pow_eq_pow_val])⟩
  let s := (z,z)⁻¹ * t
  have hs : s.1 * s.2 = 1 := by
    change z⁻¹ * t.1 * (z⁻¹ * t.2) = 1
    rw [mul_mul_mul_comm, ← hz]
    group
  refine ⟨z^(-1:ℤ),s,?_,by rw [p.toSys_T,hs]; simp⟩
  have e := hx.isMHS.exhausts.mul (z,z) s
  rw [show (z,z) * s = t from mul_inv_cancel_left ..,
    hx.realizes.pureWeight,gl_smul_mul,one_mul] at e
  exact e

variable [HComparisonTheorem] [Domains]

lemma orbit_result (av : OneGeometric) (mt : MTGeo) (frames : MTFrames)
    {τ} (h : IsSiegel τ) (hx : b.Model X) (hj : b.mark.J = C τ)
    {ι : Type} [Finite ι] {r : ℕ} {j : FlagJet g ι r}
    (d : Flags.Admissible X.P j) (hk : IsRationalPoint qbar (Flags.act X.P j))
    {E : IntermediateField qbar ℂ} (he : E ≤ FT) :
    OrbitResult E (symMT τ) j := by
  have hg : HGeometric X := av _ _ _ _ hx.realizes.isOneMotivic
  rw [← mt_eq hx h hj, ← hg.hComparison.group_eq]
  refine orbit_of_period d hk X.zClosed_group (X.definedOver_group.of_rat qbar)
    (fun _ => X.jump_mem_group) E ?_
  intro s
  obtain ⟨_,Y,hY,hm⟩ := tensorClosed_isMixedTate.capture_periodField
    (fun x : s => x.val.val) (fun x => he x.val.prop)
  obtain ⟨ip,p,e⟩ := frames hY
  have hy : HGeometric p.toSys :=
    mt _ _ _ _ (tensorClosed_isMixedTate.iso hY e)
  have hgen := (HComparisonTheorem.comparison (.sum hg hy)).generic
  rw [hg.hComparison.group_eq]
  refine (X.radial_dense p.toSys (radial_approx hx p)).trans (zClosure_mono ?_)
  rintro _ ⟨c,u,hu,hr,rfl⟩
  have hi : (u⁻¹,1) ∈ X.joint p.toSys := by simpa using (X.joint p.toSys).inv_mem hu
  have rat : IsRationalPoint qbar (glSum (u⁻¹,(1 : GL ip ℂ))) := by
    intro σ hs
    rw [twist_glSum,twist_inv,hr σ hs,twist_one]
  obtain ⟨σ,hs,eq⟩ := Exponential.EI.jump_surj_rat hgen
    (g := ⟨_,(X.mem_joint _).mp hi⟩) rat
  have jump : (X.sum p.toSys).jump σ = glSum (u⁻¹,1) := congrArg Subtype.val eq
  rw [X.sum_jump] at jump
  obtain ⟨l,r⟩ := Prod.mk.inj (glSum_injective jump)
  rw [RSys.jump] at l r
  refine ⟨c,σ,hs,?_,by rw [l,inv_inv]⟩
  intro x hx
  exact hs.matrixField (inv_mul_eq_one.mp r).symm
    ⟨_,e.generatedBy.matrixField_le (hm ⟨x,hx⟩)⟩

end OAI.NumberTheory.Transcendence.MixedTate.Jets

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open MumfordTate
open scoped Matrix.Norms.Elementwise

public theorem Theorem.assemblyStep [RealizationTheory] [HComparisonTheorem]
    [Domains] [LevelDatumTheory] [Models] [ThetaJet] [CellTheory]
    (av : OneGeometric) (mt : MTGeo) (frames : MTFrames) :
    Theorem := by
  intro _ _ _ _ _ _ A Γ ha hf S u hu τ hs ι _ y hy
  have hg := LevelDatumTheory.good A ha hf
  have har := (Models.arithmetic _ _ hg hu τ).mp hs
  have ht := Models.theta_fit _ _ hg hu τ hy
  constructor
  · obtain ⟨f,hf,l,r⟩ := ht.iso.exists_inverse
    have e : f 0 = τ := by rw [← ht.zero]; exact l.self_of_nhds
    rw [ht.zero] at hf r
    refine ⟨_,e,⟨hf,y ∘ u,?_⟩,r⟩
    rw [e]
    exact ⟨ht.iso.holAt,r,l⟩
  intro f hb E he
  rw [(LevelDatumTheory.special A ha hf hu).eq_mt]
  have sym := A.sym_at τ
  obtain ⟨_,_,hj,_,hx,h⟩ := ThetaJet.equip A.D τ har (y ∘ u) ht f hb
  have orb (r) := orbit_result av mt frames sym.siegel hx hj (h r).1 (h r).2 he
  exact ⟨orb, CellTheory.tower sym f hb.iso (by rw [hb.value]) E orb⟩

end OAI.NumberTheory.Transcendence.MixedTate.Jets
