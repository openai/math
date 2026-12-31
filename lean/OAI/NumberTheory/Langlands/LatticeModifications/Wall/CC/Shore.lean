module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Sails
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.View
import OAI.AlgebraicGeometry.Langlands.WeierstrassDomain

/-!
# Baking a booklet
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open AlgebraicGeometry.Langlands

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open Sampling Duo

variable {f : Fan S} {e : Season f F} {T : Trait S} {N : Precision S}

open Berk Affinoid

/-- Any function on fitting pairs, continuous along central-vector displays. -/
def ReadsFlat (V : e.Pair → ℝ) : Prop :=
  ∀ {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
    (x : e.C.FlatArc A) (v : F.FlatVec S.Rung A),
    ∃ g : Berk A → ℝ, Continuous g ∧
      ∀ p, g (pt p) = V (fanout e (x.eval p) (v.atPt p)).site

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

private lemma continua {V : e.Pair → ℝ} (hv : ReadsFlat V)
    (h : e.Active T N) (x : e.C.Framed)
    (z : F.FlatVec (Ix S) A) (hz : ∀ i, ‖z i‖ < 1)
    {U : Set (Berk A)} (hu : IsRegion F.K U)
    (hb : ∀ p, pt p ∈ U → ∀ r, ‖z.atPt p (.inr r)‖ ≤ ‖tick e r‖) :
    ∃ g : Berk A → ℝ, ContinuousOn g U ∧
      ∀ p, pt p ∈ U → g (pt p) = V ((sails e x).site (z.atPt p)) := by
  classical
  by_cases empty : ¬∃ p : A →ₐ[F.K] F.K, pt p ∈ U
  · exact ⟨_,continuousOn_const (c:=0),fun p hp => (empty ⟨p,hp⟩).elim⟩
  obtain ⟨B,f,d⟩ := hu
  obtain ⟨p,hp⟩ := not_not.mp empty
  obtain ⟨p,rfl⟩ := d.surj_pt hp
  let : Nonempty (Berk B) := ⟨pt p⟩
  let : Nontrivial B := p.domain_nontrivial
  let y : F.FlatVec (Ix S) B := fun i => (F.mapPerf f).ball (z i)
  have eq (p : B →ₐ[F.K] F.K) : y.atPt p = z.atPt (p.comp f) :=
    funext fun i => Subtype.ext (Ban.eval_map ..)
  have y1 i : ‖y i‖ < 1 := ((F.mapPerf f).bound (z i).val).trans_lt (hz i)
  have ypt (p : B →ₐ[F.K] F.K) r : ‖y.atPt p (.inr r)‖ ≤ ‖tick e r‖ := by
    rw [eq]
    exact hb _ ((map_pt f p) ▸ d.mem (pt p)) _
  have yb r : ‖y (.inr r)‖ ≤ ‖tick e r‖ :=
    (Ban.norm_le_iff (f := (y (.inr r) : Ban F.K B)) (norm_nonneg _)).mpr fun p => ypt p r
  obtain ⟨w,hw,-⟩ := ratio_flat h yb
  obtain ⟨a,ha⟩ := center x y1
  obtain ⟨g,cg,eg⟩ := hv a w

  let l := Function.invFun (Berk.map f)
  have lh := Function.leftInverse_invFun d.injective
  have cl : ContinuousOn l U := by
    refine d.isClosedEmbedding.isEmbedding.continuousOn_iff.mpr
      (continuousOn_id.congr fun x hx => ?_)
    obtain ⟨x,rfl⟩ := d.surj hx
    exact congrArg (Berk.map f) (lh x)
  refine ⟨g ∘ l,cg.comp_continuousOn cl,fun p hp => ?_⟩
  obtain ⟨q,rfl⟩ := d.surj_pt hp
  have inv : l (Berk.map f (pt q)) = pt q := lh _
  rw [Function.comp_apply,← map_pt,inv,eg,← eq,← hw,← ha,
    ← scene_site x (ypt q)]
  rfl

lemma booklet (button : ButtonAPI) (h : e.Active T N)
    {V : e.Pair → ℝ} (hv : ReadsFlat V)
    (x) {s} (hs : 0 < s) (vg : VG F.K s) :
    e.C.duo.Booklet (e.eye x s) V := by
  obtain ⟨x,rfl⟩ := exists_x x
  obtain ⟨c,hc⟩ := vg
  let τ : Ix S → F.K := Sum.elim (fun _ => c) (fun r => tick e r)
  have tn i : τ i ≠ 0 := by
    rcases i with i | i
    · exact norm_pos_iff.mp (hc.symm ▸ Real.exp_pos _ : 0 < ‖c‖)
    · exact Subtype.coe_ne_coe.mpr (tick_ne h i)
  have to1 i : ‖τ i‖ < 1 := by
    rcases i with i | i
    · exact hc.trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs))
    · exact (norm_tick h i).trans_lt (Real.exp_lt_one_iff.mpr
        (neg_neg_of_pos ((gate_native h _).pos _)))
  obtain ⟨r,z,rp,r1,hz,im⟩ := F.wide_disk τ tn (fun _ => 1) to1 (fun _ => le_rfl)
  obtain ⟨a,ha⟩ := double x hz
  let U : Set (Berk (TateAlg (Ix S) F.K)) := {p | ∀ i, p (TateAlg.X i) ≤ ‖r‖}
  have hu : IsRegion F.K U := by
    have eq : U = cut (fun i => r⁻¹ • TateAlg.X i) := by
      ext p
      simp only [U,cut,Set.mem_ofPred_eq,Berk.apply_smul,norm_inv,
        inv_mul_le_iff₀ rp,mul_one]
    rw [eq]
    exact isRegion_cut ..

  have hi p (hp : pt p ∈ U) r : ‖z.atPt p (.inr r)‖ ≤ ‖tick e r‖ :=
    im.subset ⟨p,hp,rfl⟩ (.inr r)
  have hc' i : ‖τ (.inl i)‖ = Real.exp (-s) := hc
  obtain ⟨g,hg,eg⟩ := continua hv h x z hz hu hi
  refine ⟨Ix S,inferInstance,a,r,rp,r1,?_,?_,g,hg,
    fun p hp => by rw [eg p hp,ha]⟩
  · intro p hp
    rw [ha,← scene_site x (hi p hp)]
    refine ⟨Cradle.here _ h,?_⟩
    exact x.button_near (.const hs) (z:=z.atPt p ∘ Sum.inl) fun i =>
      (im.subset ⟨p,hp,rfl⟩ (.inl i)).trans (hc' i).le
  · rintro y ⟨hy,hx⟩ t
    obtain ⟨w,l,r,k⟩ := sails_dense x button h hs hy hx t
    have bound i : ‖w i‖ ≤ ‖τ i‖ := by
      cases i with
      | inl i => rw [hc']; exact l i
      | inr i => exact r i
    obtain ⟨p,hp,rfl⟩ := im.symm.subset bound
    exact ⟨p,hp,by rw [ha]; exact k⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
