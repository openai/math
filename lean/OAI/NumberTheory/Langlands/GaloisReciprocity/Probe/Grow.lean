module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.HasSt
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Staff
public import OAI.NumberTheory.Langlands.CoreArchAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stages
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SatakeAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.Param.ArchWeights
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.Param.FactorTwist
import OAI.NumberTheory.Langlands.Param.Rigidity
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.Clebsch
import OAI.NumberTheory.Langlands.LocInduction
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch

/-!
# Growing long strings

By tensor recurrence, adjunction, and positivity. No need for irreducibility
of an actual symmetric power on the Galois side. The global parameters
alternate multiplying by R and its dual.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open Langlands

open Langlands.GlobalLanglandsGroup _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]

section

variable {e : ClosureHom ℚ ℚ} {v : FinPlace ℚ}

private structure Good (n : ℕ) (P : Param (ZF K e)) (A : Param (LocalWeil v.Comp)) : Prop where
  alg : P.LAlg
  unit : P.Unitary
  loc : P.locFin v = A.sp n
  dim : A.dim = 1


variable {K}
  {P Q R : Param (ZF K e)} {A B C : Param (LocalWeil v.Comp)} {n : ℕ}

private lemma Good.simple (h : Good K n P A) : P.Simple :=
  have s : (P.locFin v).Simple := by
    rw [h.loc,Param.simple_sp]
    exact Param.simple_of_dim_one h.dim
  P.simple_of_comp _ s

variable [ArchAPI K]

private lemma Good.dual (h : Good K n P A) : Good K n P.dual A.dual where
  alg := h.alg.dual
  unit := h.unit.dual
  loc := by
    have h := h.loc
    simp only [Param.locFin] at *
    rw [← Param.dual_comp,h,Param.dual_sp]
  dim := by simp [h.dim]

private lemma next (hp : Good K n P A) (hq : Good K (n+1) Q B) (hr : Good K 1 R C)
    (mul : A*C = B) (le : Q ≤ P*R) :
    ∃ T, Good K (n+2) T (B*C.dual) ∧ T ≤ Q*R.dual := by
  have h : P ≤ Q*R.dual := by
    rw [hq.simple.le_iff, Q.homDim_comm] at le
    rwa [hp.simple.le_iff,mul_comm Q, ← hp.unit.homDim_mul_left hr.unit hq.unit]
  obtain ⟨T,hT⟩ := exists_add_of_le h
  have ht : T ≤ Q*R.dual := by rw [hT]; exact le_add_self
  refine ⟨T, ⟨(hq.alg.mul hr.alg.dual).of_le ht,
    (hq.unit.mul hr.unit.dual).of_le ht, ?_, by simp [hq.dim,hr.dim]⟩, ht⟩
  have hh : P.locFin v + T.locFin v = Q.locFin v * R.dual.locFin v := by
    simp only [Param.locFin,← Param.comp_add, ← Param.comp_mul,hT]

  have m : C.dual*B = A := by
    rw [← mul,mul_left_comm,Param.dual_mul_of_dim_one hr.dim,mul_one]
  rw [hp.loc,hq.loc,hr.dual.loc,Param.sp_mul_sp_succ _ _ _ 0,
    mul_comm (B.sp n),Param.sp_zero_mul_sp,m] at hh
  exact add_left_cancel (hh.trans (add_comm ..))


variable (K e v) [HasSt K]

private lemma seed : ∃ (P : Param (ZF K e)) (A : Param (LocalWeil v.Comp)), Good K 1 P A := by
  obtain ⟨P,A,dim,loc,arch⟩ := HasSt.exists_st (K := K) e v
  let w : InfinitePlace ℚ := default
  have hw : absDegree w.Comp = 1 := w.absDegree_comp.trans
    (InfinitePlace.mult_isReal ⟨w,IsTotallyReal.isReal w⟩)
  have mem σ : ∀ a ∈ P.archWeights σ, LIntegral a ∧ a.2.re = 0 := by
    rw [Subsingleton.elim σ ((archEmb w.Comp).comp (algebraMap ℚ _)),
      P.archWeights_comp w _ (isometry_archEmb _),arch,
      Param.weights_param_archEmb (b := .plane 2 0) hw.symm]
    intro a ha
    simp [ArchBlock.weights] at ha
    rcases ha with rfl | rfl
    · exact ⟨(lIntegral_iff _).mpr ⟨1,-1,by norm_num⟩,rfl⟩
    · exact ⟨(lIntegral_iff _).mpr ⟨-1,1,by norm_num⟩,rfl⟩
  exact ⟨P,A,fun σ a h => (mem σ a h).1,
    (Param.unitary_iff_arch _ (algebraMap ..)).mpr (fun a h => (mem _ a h).2), loc, dim⟩


private lemma grow (n : ℕ) :
    ∃ (P Q R : Param (ZF K e)) (A B C : Param (LocalWeil v.Comp)),
      Good K n P A ∧ Good K (n+1) Q B ∧ Good K 1 R C ∧ A*C = B ∧ Q ≤ P*R := by
  induction n with
  | zero =>
    obtain ⟨P,A,h⟩ := seed K e v
    exact ⟨1,P,P,1,A,A,⟨Param.lAlg_one,Param.unitary_one,
      by simp [Param.locFin],Param.dim_one⟩,h,h,(one_mul _),(one_mul _).ge⟩
  | succ n ih =>
    obtain ⟨P,Q,R,A,B,C,hp,hq,hr,m,le⟩ := ih
    obtain ⟨T,ht,le⟩ := next hp hq hr m le
    exact ⟨Q,T,_,B,_,_,hq,ht,hr.dual,rfl,le⟩

end


public theorem hasStaff [PeriodRings] [GeoAPI] [SatakeAPI K] [BackwardZero K]
    [ArchAPI K] [LocMackey K] [HasSt K] : HasStaff K where
  get {F} _ _ {e} {ℓ} _ {ι} _ q n := by
    let a : MotionArc K (.id ℚ) e := .incl K e rfl
    let b : LocalMaps a.f.base := default
    let v := FinPlace.ratEquiv.symm q
    obtain ⟨P,_,_,A,_,_,hp,-⟩ := grow K (.id ℚ) v n
    obtain ⟨X,hx,s⟩ := BackwardZero.autImage ι hp.alg hp.unit
    have t := s.res hx.finitelyRamified a
    have c : Cool ι (X.galRes a.f) :=
      ⟨hx.galRes _, (t.hasWeight_iff _).mp (Param.hasWeight_zero.mpr (hp.unit.comp _))⟩
    refine ⟨_, c, ?_, ?_⟩
    · intro w hw
      rw [t.aut_eq]
      change ∃ _, (P.comp a.map).locFamily.finite w = _
      have eq : w.restrict a.f.base = v := FinPlace.ratEquiv.injective
        ((FinPlace.ratEquiv_apply _).trans ((w.p_restrict _).trans
          (hw.trans (Equiv.apply_symm_apply _ _).symm)))
      have loc : ∃ D, P.locFamily.finite (w.restrict a.f.base) = Param.sp D n :=
        eq.symm ▸ ⟨A,hp.loc⟩
      rw [Param.locFamily_arc a b]
      obtain ⟨D,hD⟩ := loc
      simp [ParamFamily.bc, -Param.locFamily_finite,hD,LocalMaps.mapFin]
    · rw [← t.dim,Param.dim_comp,← P.dim_comp (locFin _ _ v), ← Param.locFin,
        hp.loc,Param.dim_sp,hp.dim]
      simp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
