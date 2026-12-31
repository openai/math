module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.PrincipalizeLaw.Principalize
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BaseAir
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Swatch

/-!
# Equivariant principalization and minima
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

namespace Crewed
namespace Held

variable [StampAPI] [ClimateAPI S] [ChartedAPI R.k] [LandAPI S]
  [RakeAPI R.toGround] [LiftAPI R.toGround]
  {X : Model O T} (o : O.Valid) (x : X.farm.job.Clean)
include o x

lemma ideal {I} (w : Weed X.farm.job I) (i : X.gd.KeepsIdeal I) :
    ∃ Y : Model O T, ∃ a : Y.Hoist X, a.Noble ∧
      (I.pull a.map).Principal ∧ ∃ D, Prize a.farmMap I D := by
  obtain ⟨Z,r,D,e,amp⟩ := RakeAPI.one x w
  have s : X.farm.arrow.Raises Z := r.raises (Model.climate x o).arrow.toFine (by
    rintro _ rfl
    exact i)
  obtain ⟨B,rfl⟩ := (Model.theater x).stage r.noble s
  let a := X.down B
  have h : a.Noble := r.noble
  exact ⟨_,a,h,r.principal _ rfl,win (Model.climate h.clean o) w i _ rfl D e amp⟩

variable [LinkAPI R.toGround]

lemma step {d e : VDiv X.farm.param} (hd : d.Effective) (he : e.Effective) :
    ∃ Y : Model O T, ∃ a : Y.Hoist X, a.Noble ∧
      ∃ c : VDiv Y.farm.param,
        ∀ y : Y.farm.param.Touch, y.val c =
          min (y.eval (a.farmMap.transplant.fee (RealCoeff.of d)))
            (y.eval (a.farmMap.transplant.fee (RealCoeff.of e))) := by
  obtain ⟨I,p⟩ := pattern hd
  obtain ⟨J,q⟩ := pattern he
  have m := Model.climate x o
  have r := m.good.toRegular
  have hI : X.farm.job.nz ⊆ I.good :=
    Set.compl_subset_compl.mpr (p.vanishing r)
  have w : Weed X.farm.job (I ⊔ J) :=
    ⟨p.fg.sup q.fg,hI.trans (QIdeal.good_mono le_sup_left)⟩
  obtain ⟨Y,a,h,-,D,b⟩ := ideal o x w (by
    change (I ⊔ J).pull X.farm.arrow.src = (I ⊔ J).pull X.farm.arrow.dst
    rw [QIdeal.pull_sup,QIdeal.pull_sup,p.matching m m.arrow,q.matching m m.arrow])
  exact ⟨_,a,h,_,fee_min a.farmMap p.fg (p.vanishing r) q.fg (q.vanishing r)
    b.height p.height q.height⟩

end Held

variable [StampAPI] [ClimateAPI S] [ChartedAPI R.k] [LandAPI S]
  [RakeAPI R.toGround] [LiftAPI R.toGround] [LinkAPI R.toGround]

lemma provePrincipalizeLaw : PrincipalizeLaw S where
  ideal := Held.ideal
  fee {O T X} o x {d e} hd he := by
    obtain ⟨r⟩ := (Model.climate x o).rows
    obtain ⟨n,m,hm,E,hE,fE⟩ := r.bounded (hd.sub he)
    let D := n • VDiv.scalar X.farm.param
    let A := RealCoeff.of D
    have eE : m • (A - (d-e)) = RealCoeff.of E := by
      unfold A D
      rw [map_nsmul]
      exact fE
    have hD : D.Effective := (VDiv.effective_scalar _).nsmul _
    obtain ⟨Y,a,h,c,p⟩ := Held.step o x (hD.nsmul m) hE
    have rA : RealCoeff.Rational (a.farmMap.transplant.fee (d-A)) :=
      RealCoeff.Rational.map _ (hd.sub (RealCoeff.rational_of D))
    refine ⟨_,a,h,_, rA.add ((RealCoeff.rational_of c).smul (m : ℚ)⁻¹), ?_⟩
    intro y
    rw [map_add,map_rat_smul, Parameter.Touch.eval_of, p, ← eE,map_nsmul RealCoeff.of]
    change _ + _ • min (y.eval (a.farmMap.transplant.fee (m • A))) _ = _
    simp only [map_nsmul,nsmul_eq_mul,Rat.smul_def,Rat.cast_inv,Rat.cast_natCast,map_sub]
    rw [← mul_min_of_nonneg _ _ (by positivity), inv_mul_cancel_left₀ (by positivity),
      add_min]
    congr 1 <;> abel

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
