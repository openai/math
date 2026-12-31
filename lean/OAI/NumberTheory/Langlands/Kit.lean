module

public import OAI.NumberTheory.Langlands.ExternalWide
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltConsequences
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichSlice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RecoveryUI
import OAI.NumberTheory.Langlands.BiATBasic

/-!
# Escaped coefficients: integration
-/

@[expose] public section

noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

theorem Fmt.surjective_map {A B : Ac.{0}} {F : AF A B}
    (hf : F.Full) (hs : Function.Surjective F.obj) {ι : Type} :
    Function.Surjective (fun p : Fmt A ι => p.map F) := by
  rintro ⟨X,Y,g⟩
  obtain ⟨X,rfl⟩ := hs X
  obtain ⟨Y,rfl⟩ := hs Y
  choose f h using fun i => hf (g i)
  exact ⟨⟨X,Y,f⟩, congrArg (Fmt.mk (F X) (F Y)) (funext h)⟩

theorem PortVal.admissible_of_restrict
    {A B : Ac.{0}} [Abel A] [Tensor A] [Measured A] [Abel B] [Tensor B] [Measured B]
    {ι : Type} [Fintype ι] {v : PortVal B ι}
    {F : TFun A B} (h : F.toAF.Scales 1)
    (hf : F.toAF.Full) (hs : Function.Surjective F.obj)
    (hv : (v.restrict F.toAF).Admissible) : v.Admissible := by
  choose g e using Fmt.surjective_map (ι := ι) hf hs
  let G : PortVal A ι → PortVal B ι :=
    fun u => (u.src,u.tgt,fun q => u.rk (g q))
  have cg : Continuous G :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk
      (continuous_pi fun _ => (continuous_apply _).comp continuous_snd.snd))
  have idG (w : PortVal B ι) : G (w.restrict F.toAF) = w :=
    PortVal.ext rfl rfl fun q => congrArg w.rk (e q)
  rw [← idG v]
  refine closure_minimal ?_ (PortVal.isClosed_admissible.preimage cg) hv
  rintro _ ⟨p,rfl⟩
  have h' := portVal_scales p (T := (tensorBi B).pre (AF.id _) F.toAF)
    (S := tensorBi A) h ⟨F.mul,F.mul_nat⟩
  rw [one_smul, ← Fmt.portVal_restrict] at h'
  change (G (p.portVal (tensorBi A))).Admissible
  rw [← h', idG]
  exact admissible_portVal _

end OAI.NumberTheory.Langlands.Law

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

open Law

variable {R : Arith} [NeutralTensor R]

/-- Torsion ports become admissible. -/
theorem TiltComparison.admissible [Truncates R] [PortCriterion]
    (h : R.TiltComparison) {n} (p : Fmt R.C (Fin n))
    (hs : IsTorsion p.src) (ht : IsTorsion p.tgt) :
    (R.degReading.port p R.nObj).Admissible := by
  let w := R.forgetTors
  let q : Fmt R.Tors (Fin n) := ⟨⟨_,hs⟩,⟨_,ht⟩,p.arr⟩
  let S := (R.torsAction.restrict R.nObjT).toBiAF
  have hh := R.degReading.vals_map (S := S) (T := tensorBi R.C) (F := w)
    (j := R.nObj) (.refl _) q
  rw [degReading_pre w R.torsSub.incl_exact R.deg_forgetTors] at hh
  change R.degReading.port p R.nObj = q.portVal S at hh
  rw [hh]
  exact (realizable_iff_portVal _).mp h.tors q

private theorem deg_pre {A B : Arith} (m : Map A B) :
    B.degReading.pre m.c = A.degReading := by
  refine Reading.ext m.deg_eq fun f => ?_
  change B.deg (m.c.map f).range.obj = A.deg f.range.obj
  rw [← m.deg_eq]
  exact B.deg_iso ((m.c.map f).range.incl_monic.iso (m.exactC.map_monic f.range.incl_monic)
    ((m.c.map f).range.range_incl.trans (m.exactC.sub_range f).symm))

theorem PresentedAtN.based {X : R.C} (h : PresentedAtN X) : Based X := by
  obtain ⟨ht,a,B,i,p,h⟩ := h
  have e := R.toRat_exact h
  refine (Based.of_covered ((Based.neutral a).covered.of_epi
    (f := R.toRat.map i) ?_)).of_epi h.epic
  exact fun x => (e.exact x).mp (ht.zero.all_eq_zero _)

theorem receptive_of_tilt [Truncates R.based] [PortCriterion]
    (h : R.based.TiltComparison) : Receptive R := by
  intro n p hs ht
  let q : Fmt R.based.C (Fin n) := ⟨hs.based.lift, ht.based.lift, p.arr⟩
  have hv := h.admissible q ⟨hs.1.zero⟩ ⟨ht.1.zero⟩
  let j := unbase_strong (R := R)
  refine PortVal.admissible_of_restrict (F := j.neutral)
    ⟨j.exact_neutral,fun X => by rw [j.len_neutral,one_mul],zero_le_one⟩
    (fun _ _ f => ⟨f,rfl⟩)
    (fun a => ⟨toBasedN a, Subtype.ext (unbase_ofN a)⟩) ?_
  have hh := R.degReading.port_map q R.basedC.inclT R.based.nObj
  change _ = (R.degReading.pre R.unbase.c).port q R.based.nObj at hh
  rw [deg_pre] at hh
  rw [← hh] at hv
  exact hv

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

theorem ALim.portSurj_b {I : Type} {U : UFrame I} {R : I → Arith}
    {T L : Arith} {s : Map T L} (l : ALim U R s) : l.b.toAF.PortSurj := by
  refine AF.portSurj_of_roof l.cover (fun {X Y} f => ?_)
  let b := l.bridge (UISeq.ui Y)
  obtain ⟨A,e,w,h⟩ := b.lift_arrow (D := l.b X) (T.obj.map f)
  let j : IsoA (l.b e.source) (l.b X) := ⟨e.iso.hom,e.iso.inv,e.iso.hom_inv,e.iso.inv_hom⟩
  refine ⟨e.source,j, UISeq.mor e.source Y w, ?_⟩
  refine Eq.trans ?_ (congrArg (fun g => e.iso.hom ≫ₐ g) h)
  exact ((e.iso.hom_inv_seq (T.obj.map (l.b.map (UISeq.mor e.source Y w)) ≫ₐ aid _)).trans
    (Mor.seq_aid _)).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
