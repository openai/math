module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PorticoShift
public import OAI.NumberTheory.Langlands.AG.VDivNear
public import OAI.NumberTheory.Langlands.AG.Eval
public import OAI.NumberTheory.Langlands.AG.Sturdy

/-!
# Pulling vertical fees
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

variable {R : Roster} {S S' : Shape R} {O : Layer S} {O' : Layer S'}
  {T : Trait S} {T' : Trait S'} {U : Space R.k}

namespace Portico

variable {M : Model O T} {N : Model O' T'} {src : U ⟶ M.space} (P : Portico M N src)

lemma value_eq {A} (u : U A) :
    N.param.val (P.tgt.app u) = M.param.val (src.app u) :=
  congrArg (core.proj R.p _) (P.base u)

lemma away : (M.param.onChoices src).Away N.param P.tgt :=
  fun _ u h => by rw [P.value_eq u]; exact h

open Classical in
/-- Pullback of integral vertical divisors. -/
def toll : VDiv N.param →+ VDiv M.param :=
  if h : Function.Bijective (VDiv.pull (M.gd.restrictMap src) (M.param.choicesAway src))
  then
    (AddEquiv.ofBijective _ h).symm.toAddMonoidHom.comp (VDiv.pull P.map P.away)
  else 0

/-- Pullback of vertical fees. -/
def fee : VDivR N.param →ₗ[ℝ] VDivR M.param :=
  RealCoeff.map P.toll

lemma fee_rational {d} (h : RealCoeff.Rational d) : RealCoeff.Rational (P.fee d) :=
  h.map P.toll

lemma fee_of (d) : P.fee (RealCoeff.of d) = RealCoeff.of (P.toll d) :=
  RealCoeff.map_of _ _

variable [VNearAPI R.k]

lemma restrict_toll (d) :
    VDiv.pull (M.gd.restrictMap src) (M.param.choicesAway src) (P.toll d) =
      VDiv.pull P.map P.away d := by
  rw [toll, dite_eq_left (VNearAPI.bijective P.cover)]
  exact (AddEquiv.ofBijective _ (VNearAPI.bijective P.cover)).apply_symm_apply _

lemma restrict_fee (d) :
    VDivR.pull (M.gd.restrictMap src) (M.param.choicesAway src) (P.fee d) =
      VDivR.pull P.map P.away d := by
  suffices (VDivR.pull (M.gd.restrictMap src) (M.param.choicesAway src)).comp P.fee =
      VDivR.pull P.map P.away from DFunLike.congr_fun this d
  apply RealCoeff.ext
  intro D
  rw [LinearMap.comp_apply, fee_of, VDivR.pull_of, VDivR.pull_of, restrict_toll]

lemma toll_scalar :
    P.toll (VDiv.scalar _) = VDiv.scalar _ := by
  apply (VNearAPI.bijective P.cover).injective
  rw [restrict_toll, VDiv.pull_scalar _ _ 1, VDiv.pull_scalar _ _ 1]
  · intro _ _; rw [pow_one]; rfl
  · intro _ _; rw [pow_one]; exact P.value_eq _

lemma fee_scalar :
    P.fee (VDivR.scalar _) = VDivR.scalar _ := by
  rw [VDivR.scalar, fee_of, toll_scalar]; rfl

lemma eval_fee (A : ValEnv R.k) (u : U A.R) (h : M.param.val (src.app u) ≠ 0) (d) :
    VDivR.eval A (src.app u) h (P.fee d) =
    VDivR.eval A (P.tgt.app u) (by rw [P.value_eq]; exact h) d := by
  have h' : (M.param.onChoices src).val u ≠ 0 := h
  exact (VDivR.eval_pull _ h' _ (M.param.choicesAway src) (P.fee d)).symm.trans
    ((congrArg (VDivR.eval A u h') (P.restrict_fee d)).trans
    (VDivR.eval_pull _ h' _ P.away d))

section
variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
    {f g : X ⟶ Y} {a : GD.Map G H f} {b : GD.Map G H g}

private lemma cl_congr (e : f = g) (h : a.arr = b.arr) (d) :
    EPicR.pull a d = EPicR.pull b d := by
  subst g
  cases a; cases b; cases h; rfl

private lemma vd_congr {t : Parameter G} {u : Parameter H}
    {v : t.Away u f} {w : t.Away u g}
    (e : f = g) (h : a.arr = b.arr) (d) :
    VDiv.pull a v d = VDiv.pull b w d := by
  subst g
  cases a; cases b; cases h; rfl

end

lemma cl_fee (d) :
    EPicR.pull (M.special.gd.restrictMap (M.gate src)) (M.cl (P.fee d)) =
    EPicR.pull P.spMap (N.cl d) := by
  have eq : EPicR.pull (M.gd.restrictMap src) (VDivR.cls (P.fee d)) =
      EPicR.pull P.map (VDivR.cls d) := by
    rw [←VDivR.cls_pull _ (M.param.choicesAway src), restrict_fee, VDivR.cls_pull]
  change EPicR.pull _ (EPicR.pull M.gdSp _) = EPicR.pull _ (EPicR.pull N.gdSp _)
  calc
    _ = EPicR.pull (M.embark src)
        (EPicR.pull (M.gd.restrictMap src) (VDivR.cls (P.fee d))) := by
      rw [←EPicR.pull_comp, ←EPicR.pull_comp]
      exact cl_congr (pb.condition ..) rfl _
    _ = _ := by
      rw [eq, ←EPicR.pull_comp, ←EPicR.pull_comp]
      exact (cl_congr P.sp_comm P.spMap_comm _).symm

lemma toll_effective (m : M.param.Regular) (n : N.param.Good)
    {d} (h : VDiv.Effective d) :
    (P.toll d).Effective ∧
    ptMap src ⁻¹' (P.toll d).supp = ptMap P.tgt ⁻¹' d.supp := by
  obtain ⟨L,rfl,s,hs⟩ := h
  let K := (P.toll L.div).rep
  have e : K.div = P.toll L.div := VDiv.div_rep _
  let K' := K.pull (M.gd.restrictMap src) (M.param.choicesAway src)
  let L' := L.pull P.map P.away
  obtain ⟨i,hi⟩ := show L'.Rel K' from (VLine.div_eq_iff ..).mp (by
      unfold L' K'
      rw [←VDiv.pull_div, ←VDiv.pull_div, e, restrict_toll])
  let r := (s.pull P.tgt).map i.hom.hom
  have hr : K'.Extends r := (hs.pull P.map P.away).map i.hom hi
  have hri : K'.line.sheaf.Inv r := ((hs.inv n).pull P.map).map _
  obtain ⟨q,hq,eq⟩ := VNearAPI.desc P.cover K r hr hri
  rw [←e]
  refine ⟨hq.effective, ?_⟩
  rw [hq.supp m, hs.supp n.toRegular, ←QC.Sec.zeroSet_pull, ←QC.Sec.zeroSet_pull,
    eq]
  exact QC.Sec.zeroSet_iso _ ((EQC.forget _).mapIso i)

lemma fee_eff_supp (m : M.param.Regular) (n : N.param.Good)
    {d} (h : VDivR.Eff d) :
    VDivR.Eff (P.fee d) ∧
    ptMap src ⁻¹' VDivR.supp (P.fee d) = ptMap P.tgt ⁻¹' VDivR.supp d := by
  obtain ⟨a,ha,b,hb,e⟩ := h
  have e' : a • P.fee d = RealCoeff.of (P.toll b) := by
    rw [←map_nsmul, e, fee_of]
  obtain ⟨i,j⟩ := P.toll_effective m n hb
  exact ⟨⟨a,ha,_,i,e'⟩, by
    rw [VDivR.supp_eq m i ha e', VDivR.supp_eq n.toRegular hb ha e]
    exact j⟩

lemma gate_supp (m : M.param.Regular) (n : N.param.Good)
    {d} (h : VDivR.Eff d) :
    ptMap (M.gate src) ⁻¹' (ptMap M.spIncl ⁻¹' VDivR.supp (P.fee d)) =
    ptMap P.sp ⁻¹' (ptMap N.spIncl ⁻¹' VDivR.supp d) := by
  ext p
  rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, Set.mem_preimage,
    ←ptMap_comp, ←ptMap_comp, sp_comm, Model.gate, pb.condition, ptMap_comp, ptMap_comp]
  exact Set.ext_iff.mp (P.fee_eff_supp m n h).2 _

variable {L : Layer S} {X : Model L T} {V : Space R.k} {v : V ⟶ X.space}

omit [VNearAPI R.k] in
lemma Shift.away (σ : Shift X v M src) : X.param.Away M.param σ.map.map :=
  fun _ x h => by
    have e : M.param.val (σ.map.map.app x) = X.param.val x :=
      congrArg (core.proj R.p _) (shift_base _ σ.unit _)
    rwa [e]

lemma toll_pre (σ : Shift X v M src) (d) :
    (P.pre σ).toll d = VDiv.pull σ.equivariant.map σ.away (P.toll d) := by
  have w : (X.param.onChoices v).Away (M.param.onChoices src) σ.via :=
    fun _ x h => by
      change IsUnit (M.param.val ((σ.via ≫ src).app x))
      rw [σ.comm]
      exact σ.away _ h
  apply (VNearAPI.bijective σ.cover).injective
  rw [restrict_toll, ←VDiv.pull_comp]
  change VDiv.pull (σ.total.trans P.map) (w.comp P.away) d = _
  rw [VDiv.pull_comp _ w _ P.away, ←restrict_toll, ←VDiv.pull_comp]
  exact vd_congr σ.comm rfl _

lemma fee_pre (σ : Shift X v M src) (d) :
    (P.pre σ).fee d = VDivR.pull σ.equivariant.map σ.away (P.fee d) := by
  suffices (P.pre σ).fee = (VDivR.pull σ.equivariant.map σ.away).comp P.fee from
    DFunLike.congr_fun this d
  apply RealCoeff.ext
  intro D
  rw [LinearMap.comp_apply, fee_of, fee_of, VDivR.pull_of, toll_pre]

end Portico
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
