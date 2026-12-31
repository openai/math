module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BaseAir
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Adapt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LinearTolerance
public import OAI.NumberTheory.Langlands.AG.TubeClosure.TubeLift
public import OAI.NumberTheory.Langlands.AG.QIdeal.Span
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Drain

/-!
# Proof of finite tolerance
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

namespace Crewed
namespace Tolerance

section
variable {X Y : Space R.k} (g : X ⟶ R.line)

def ideal := QIdeal.spanOne (X := X) (R.coordinate.pull g)

lemma value {A} (x : X A) :
    (ideal g).val x =
      Ideal.span ({core.proj R.p _ (g.app x)} : Set A) :=
  QIdeal.val_spanOne ..

lemma van :
    (ideal g).vanishing = ptMap g ⁻¹' R.coordinate.zeroSet := by
  ext p
  induction p using Pt.inductionField with
  | point K x =>
    rw [QIdeal.mem_vanishing,value,Ideal.span_singleton_le_iff_mem,
      Set.mem_preimage,ptMap_point,QC.Sec.zeroSet_field]
    rfl

private lemma closedOrigin : ClosedImm R.origin := by
  apply ClosedImm.of_comp (g := toPt R.line)
  · exact ClosedImm.of_isIso (𝟙 _)
  · exact R.isAffine_line.qcSepScheme.separated

lemma dies (e : Reduced X) (z : ∀ x, x ∈ (ideal g).vanishing)
    {A} (x : X A) : g.app x = (0 : R.Coord A) := by
  obtain ⟨f,rfl⟩ := closedOrigin.exists_lift e g (by
    rw [Ground.range_origin]; rintro _ ⟨x,rfl⟩
    exact Set.mem_preimage.mp ((van g).subset (z x)))
  rfl

end

variable (M : Model O T)

abbrev broad (S : Shape R) : Precision S := fun _ => some 1

abbrev airs (N : Precision S) := sway T N M.jobLift 0

abbrev blow := airs M (broad S)

abbrev dst (N) : airs M N ⟶ O.space := rocked ..

abbrev center : QIdeal (blow M) := ideal (dst M (broad S) ≫ O.t)

def coord (j : S.Panel) : blow M ⟶ R.line where
  app u := u.src.2 j
  naturality _ _ := rfl

def edge : QIdeal (blow M) := ⨆ j, ideal (coord M j)

abbrev calm := (blow M).red (edge M).vanishing

lemma quiet {A} (u : (calm M).space A) :
    u.val.src.2 = (0 : S.inputs A) := by
  funext j
  refine dies ((calm M).ι ≫ coord M j) (reduced_red _) ?_ u
  intro x
  have h : ideal (coord M j) ≤ edge M := le_iSup (fun j => ideal (coord M j)) j
  have q := (range_red (edge M).vanishing).subset (Set.mem_range_self x)
  show x ∈ ((ideal (coord M j)).pull _).vanishing
  rw [QIdeal.vanishing_pull]
  exact not_not.mp fun n => QIdeal.good_mono h n q

lemma gust_eq {A} (u : (calm M).space A) :
    (gust T (broad S) M.jobLift 0).app u.val.src = M.input.app u.val.src.1 := by
  show T.nudge _ _ _ u.val.src.2 = _
  rw [quiet]
  exact Model.still ..

def cue : (calm M).space ⟶ M.gd.arr where
  app u := ⟨u.val.src.1,u.val.actor,(gust_eq M u ▸ u.val.fits)⟩
  naturality _ _ := Reframe.Arrow.ext rfl rfl

lemma cue_over :
    (cue M ≫ M.gd.tgt) ≫ M.map = (calm M).ι ≫ dst M (broad S) := by
  apply hom_ext
  intro A u
  refine (M.equivariant.act _ _ ((cue M).app u).fits).trans ?_
  exact O.lift_congr
    ((M.equivariant.inputs u.val.src.1).trans (gust_eq M u).symm) rfl rfl

lemma good (N) :
    (ideal (dst M N ≫ O.t)).good = ptMap (dst M N) ⁻¹' O.generic := by
  have e : ideal (dst M N ≫ O.t) = (ideal O.t).pull (dst M N) := rfl
  rw [e,QIdeal.good_pull,QIdeal.good,van,Layer.generic,Ground.generic_eq]
  rfl

open Polynomial

def deepTag (T : Trait S) (N : Precision S) : Tag T (broad S) where
  u := T
  n := N
  a _ := 0
  b i := match N i with
    | none => 0
    | some n => X ^ ((n : ℕ)-1)
  diff i := by rw [sub_self,mul_zero]
  lift i := by
    change Precision.power X _ = X ^ (1:ℕ) * _
    cases N i with
    | none => exact (mul_zero _).symm
    | some n =>
      have e : 1 + ((n : ℕ)-1) = n := Nat.add_sub_of_le n.pos
      exact ((pow_add X _ _).symm.trans (congrArg (X ^ ·) e)).symm

def narrow (N : Precision S) : airs M N ⟶ blow M :=
  Adapt.adapt (deepTag T N) 0 M.jobLift

lemma narrow_dst : narrow M N ≫ dst M (broad S) = dst M N :=
  Adapt.adapt_rocked ..

lemma narrow_edge {m : ℕ} (h : Deep N (m+1)) :
    (edge M).pull (narrow M N) ≤ ((center M).pull (narrow M N))^m := by
  rw [edge,QIdeal.pull_iSup]
  apply iSup_le
  intro i A u
  rw [QIdeal.val_pull,QIdeal.val_pow,QIdeal.val_pull,value,value,
    Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem,
    Ideal.mem_span_singleton]
  let t : R.Coord A := M.jobLift.job.t.app u.src.1
  have e : (dst M (broad S) ≫ O.t).app ((narrow M N).app u) = t :=
    O.t_lift ..
  rw [e]
  suffices d : t ^ m ∣ Adapt.adjust (deepTag T N) 0 t u.src.2 i by
    simpa only [map_pow] using! map_dvd (core.proj R.p A).hom d
  have b : t ^ m ∣ aeval t ((deepTag T N).b i) := by
    unfold deepTag
    dsimp
    cases e : N i with
    | none => simp
    | some n =>
      simp only [map_pow,aeval_X]
      exact pow_dvd_pow t (Nat.le_sub_one_of_lt (h i n e))
  rw [Adapt.adjust, show (deepTag T N).a i = 0 from rfl, map_zero,mul_zero,zero_add]
  exact dvd_mul_of_dvd_left b _

variable [LandAPI S] [ChartedAPI R.k] {M}

lemma dense (x : M.Valid) (N : Precision S) :
    Dense (ptMap (narrow M N) ⁻¹' (center M).good) := by
  have b : (center M).pull (narrow M N) =
      ideal (narrow M N ≫ dst M (broad S) ≫ O.t) := rfl
  rw [← QIdeal.good_pull,b,← Category.assoc,narrow_dst,good,O.generic_job]
  let t : airs M N ⟶ R.line := (vane T N M.jobLift 0).job.t
  have h : (Job.mk _ t).nz = ptMap (dst M N) ⁻¹' O.job.nz := by
    rw [show t = dst M N ≫ O.t from (vane_t ..).symm]
    exact (⟨_,dst M N⟩ : O.job.Lift).nz
  rw [← h]
  exact (x.crisp.air N 0).dense

lemma tolerance (c : TubeClosure.Criterion R.k) (x : M.Valid) :
    ∃ d, ∀ ⦃N⦄, Deep N d → M.Loose N := by
  have w := x.sway (broad S) 0
  have sq := pb.isPullback M.map (dst M (broad S))
  let s := pb.lift _ _ (cue_over M)
  obtain ⟨m,H⟩ := TubeClosure.lift c w
    (x.charted.pb w x.layer.charted ..) (x.proper.base sq)
    (I := center M) (QIdeal.fg_span _) (by rw [center,good]; exact x.iso.base sq)
    (edge M) s rfl
  use m+1
  intro N h
  obtain ⟨b,e⟩ := H (x.sway N 0) (narrow M N) (dense x N) (narrow_edge M h)
  apply x.loose_of_steps
  refine ⟨0,b ≫ pb.fst ..,?_⟩
  rw [Category.assoc,sq.w,← Category.assoc,e]
  exact narrow_dst _

end Tolerance

lemma proveLinearToleranceLaw [LandAPI S] [ChartedAPI R.k]
    (c : TubeClosure.Criterion R.k) : LinearToleranceLaw S where
  tolerance := Tolerance.tolerance c

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
