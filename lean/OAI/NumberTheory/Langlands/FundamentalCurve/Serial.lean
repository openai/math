module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PureScalar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wired

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Subst
public import Mathlib.RingTheory.TensorProduct.Basic
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Full
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns

/-! Rove. Tensor injection with scalars and a fullness condition. -/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Shadow
open scoped Ac TensorProduct

namespace Scores
variable {k : Type} [Field k] {G : Ground} {A : Arena G} {W : Type} {P : Pool W}
  {d : Model k P} {s : Scores A d.R}

/-- A nonzero rational element generates the unit ideal in some larger
word (may avoid finitely many rows). -/
def Detonates (s : Scores A d.R) : Prop :=
  ∀ ⦃I J x⦄, Disjoint I J → x ∈ d.onWord I → s.rat x → x ≠ 0 →
    ∃ K, I ⊆ K ∧ Disjoint K J ∧ ∀ R : d.R → Prop, (∀ a b, R a → R b → R (a+b)) →
      (∀ a ∈ d.onWord K, s.rat a → ∀ b ∈ d.onWord K, s.rat b → R (a*x*b)) → R 1

variable [s.Play d] (det : s.Detonates) (pure : s.PureScalar d)
include det pure

omit det pure [s.Play d] in
private theorem relocate {I J : Finset P.I} (h : Disjoint I J) :
    ∃ r : P.Move, (∀ i ∈ J, r i = i) ∧
      Disjoint (I.map r.emb) I ∧ Disjoint (I.map r.emb) J := by
  classical
  obtain ⟨q,g⟩ := Place.exists_avoiding P.wire _ P.aleph0_le P.size
    (fun t => (P.fiber t).ge) _ (Pool.finite_small (I ∪ J))
  obtain ⟨r,e,f⟩ := Place.extend_of_disjoint (s := (J : Set P.I))
    ⟨⟨_, Subtype.val_injective⟩,fun _ => rfl⟩ q
    (fun i j t => g j ((show i.val = q j from t) ▸ Finset.subset_union_right i.property))
  have d : Disjoint (I.map r.emb) (I ∪ J) := Finset.disjoint_left.mpr fun _ m => by
    obtain ⟨i,a,rfl⟩ := Finset.mem_map.mp m
    exact (show r.emb i = q i from f i (Finset.disjoint_left.mp h a)).symm ▸ g i
  exact ⟨r,fun i b => e ⟨_,b⟩,d.mono_right Finset.subset_union_left,
    d.mono_right Finset.subset_union_right⟩

theorem separate {ι : Type} (b : ι → d.R) (ind : LinearIndependent k b)
    (S : Finset ι) (x : ι → d.R) {I J} (h : Disjoint I J)
    (mb : ∀ i ∈ S, b i ∈ d.onWord J)
    (xm : ∀ i ∈ S, x i ∈ d.onWord I ∧ s.rat (x i))
    (eq : ∑ i ∈ S, x i * b i = 0) :
    ∀ i ∈ S, x i = 0 := by
  classical
  induction S using Finset.strongInductionOn generalizing I x with
  | _ S ih =>
    intro i hi
    by_contra n
    obtain ⟨K,l,f,g⟩ := det h (xm i hi).1 (xm i hi).2 n
    obtain ⟨y,one,m,e⟩ : ∃ y : ι → d.R, y i = 1 ∧
        (∀ j ∈ S, y j ∈ d.onWord K ∧ s.rat (y j)) ∧ ∑ j ∈ S, y j * b j = 0 := by
      apply g (fun z => ∃ y : ι → d.R, y i = z ∧
        (∀ j ∈ S, y j ∈ d.onWord K ∧ s.rat (y j)) ∧ ∑ j ∈ S, y j * b j = 0)
      · rintro _ _ ⟨y,rfl,m,e⟩ ⟨z,rfl,t,k⟩
        exact ⟨fun j => y j + z j,rfl,fun j p =>
          ⟨add_mem (m j p).1 (t j p).1,s.rat_add (m j p).2 (t j p).2⟩,
          by simp only [add_mul,Finset.sum_add_distrib,e,k,zero_add]⟩
      · intro u um ur v vm vr
        refine ⟨fun j => u * x j * v,rfl,fun j p =>
          ⟨mul_mem (mul_mem um (d.mono l (xm j p).1)) vm,
            s.mul.rat (s.mul.rat ur (xm j p).2) vr⟩,?_⟩
        have z : u * (∑ j ∈ S, x j * b j) * v = 0 := by rw [eq,mul_zero,zero_mul]
        rw [← z, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j p => by
          rw [mul_assoc,(d.commute vm (mb j p) f).eq,← mul_assoc, mul_assoc u]

    obtain ⟨r,fix,new,away⟩ := relocate f
    let z j := d.move r (y j)
    have ez : ∑ j ∈ S, z j * b j = 0 := by
      have a := congrArg (d.move r) e
      rw [map_zero,map_sum] at a
      rw [← a]
      refine Finset.sum_congr rfl fun j p => ?_
      rw [map_mul, d.move_congr (mb j p) (q := 1) fix, d.move_one]
    have base : y i = z i := by unfold z; rw [one,map_one]
    have k := ih (S.erase i) (Finset.erase_ssubset hi) (fun j => y j - z j)
      (Finset.disjoint_union_left.mpr ⟨f,away⟩) (fun _ p => mb _ (Finset.mem_of_mem_erase p))
      (fun _ p => by
        obtain ⟨a,t⟩ := m _ (Finset.mem_of_mem_erase p)
        exact ⟨sub_mem (d.mono Finset.subset_union_left a)
          (d.mono Finset.subset_union_right (d.move_mem _ a)),
          s.rat_sub t ((s.pres_move r).rat_iff.mpr t)⟩)
      (by
        rw [Finset.sum_erase_eq_sub (h := hi)]
        simp only [sub_mul,Finset.sum_sub_distrib,e,ez,base,sub_self,zero_mul])
    have eqz (j) (p : j ∈ S) : y j = z j :=
      if h : j = i then h.symm ▸ base else sub_eq_zero.mp (k j (Finset.mem_erase.mpr ⟨h,p⟩))
    choose! c ec using fun j p => pure _ (m j p).2 _ _ (m j p).1
      (by rw [eqz j p]; exact d.move_mem _ (m j p).1) new.symm
    have t := linearIndependent_iff'.mp ind S c ((Finset.sum_congr rfl fun j p =>
      show c j • b j = y j * b j by rw [ec j p,Algebra.smul_def]).trans e) i hi
    have : Nontrivial d.R := ⟨⟨_,_,n⟩⟩
    exact (one_ne_zero (α := d.R)) (by rw [← one, ec i hi,t,map_zero])

end Scores

namespace Shadow.Stage

variable {k : Type} [Field k] {G : Ground} {A : Arena G} {W : Type} {P : Pool W}
  {M : Type} {m : M → Model k P} {B : Stage m}

private theorem batch {R T : Type} [Ring R] [Ring T] [Algebra k R] [Algebra k T]
    (p : R →ₐ[k] T) (h : Function.Injective p) (x : R ⊗[k] R) :
    ∃ (ι : Type) (b : ι → R) (f : ι →₀ R), LinearIndependent k (p ∘ b) ∧
      f.sum (fun i a => a ⊗ₜ b i) = x := by
  let b := Module.Free.chooseBasis k R
  obtain ⟨f,rfl⟩ := TensorProduct.eq_repr_basis_right b x
  exact ⟨_,_,_, b.linearIndependent.map' p.toLinearMap (LinearMap.ker_eq_bot.mpr h),rfl⟩

/-- Separate two factors with disjoint row maps. -/
theorem row_tensor {a : M} {s : Scores A (m a).R} [s.Play (m a)]
    (det : s.Detonates) (pure : s.PureScalar _)
    (inj : Function.Injective (B.read a)) (rat : ∀ x, s.rat (B.read a x))
    {p q : B.Rows} (d : ∀ i j, p i ≠ q j)
    (u : B.Chart →ₐ[k] B.Chart) (hu : Function.Injective u) :
    Function.Injective (Algebra.TensorProduct.lift (B.rowMap p)
      ((B.rowMap q).comp u) (fun _ _ => Commute.all ..)) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨_,b,f,ind,rfl⟩ := batch ((B.read a).comp ((B.rowMap q).comp u))
    (inj.comp ((B.rowMap_injective q).comp hu)) x
  simp only [Finsupp.sum, map_sum, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply]
  intro e
  have h := congrArg (B.read a) e
  rw [map_zero,map_sum] at h
  simp only [map_mul] at h
  choose I mI using fun i => Chart.cover (f i)
  choose J mJ using fun i => Chart.cover (u (b i))
  have ind : LinearIndependent k (fun i => B.read a (B.rowMap q (u (b i)))) :=
    ind
  have dis : Disjoint ((f.support.biUnion I).map p.emb) ((f.support.biUnion J).map q.emb) := by
    apply Finset.disjoint_left.mpr
    intro _ g k
    obtain ⟨_,_,rfl⟩ := Finset.mem_map.mp g
    obtain ⟨_,_,e⟩ := Finset.mem_map.mp k
    exact d _ _ e.symm

  apply Finset.sum_eq_zero
  intro i k
  have e := Scores.separate det pure _ ind f.support (fun j => B.read a (B.rowMap p (f j))) dis
    (fun _ r => Obs.supp (B.rowMap_mem (B.word_mono (Finset.subset_biUnion_of_mem J r)
        (mJ _)) q) a)
    (fun _ r => ⟨Obs.supp (B.rowMap_mem (B.word_mono (Finset.subset_biUnion_of_mem I r)
        (mI _)) p) a,rat _⟩) h i k
  have z : f i = 0 := B.rowMap_injective p (inj (e.trans (by rw [map_zero,map_zero])))
  rw [z,TensorProduct.zero_tmul]

end Shadow.Stage

namespace Wires
variable {k : Type} [Field k] {G : Ground} {A : Arena G}
  (W : Wires A k)

def LiveEdge : Prop :=
  ∀ {X : W.C} {f : Mor X X}, W.score.rat f → f ≠ 0 →
    ∃ (Y : W.Live) (Z : W.Live) (c : Corner (X ⊗ₒ Y.1) Z.1),
      c.Valid (fun _ _ => W.score.Strict) ∧
      ∃ g h, W.score.rat g ∧ W.score.rat h ∧ g ≫ₐ f ▷ₐ Y.1 ≫ₐ h = c.e

namespace Frame
open Mor
variable {W} {P : Pool W.Live} {d : Model k P}
  {F : W.Frame d} {s : Scores A d.R}

theorem Good.detonates [W.Laws] [s.Play d] (hF : F.Good s)
    (room : W.ClearRoom) (live : W.LiveEdge) : s.Detonates := by
  classical
  intro I J x dis m r n
  obtain ⟨u,rfl⟩ := P.exists_word I
  obtain ⟨f,rfl⟩ := hF.exists_put u m
  obtain ⟨Y,Z,c,hc,g,h,gr,hr,e⟩ := live ((hF.pres u).rat_iff.mp r)
    (fun k => n (by rw [k,hF.toSound.zero]))
  obtain ⟨T,p⟩ := full room c hc Z.2
  obtain ⟨i,k,l⟩ := P.fresh_finset (u.rows ∪ J) Y
  let y := P.single Y i k
  have dy : Disjoint u.rows y.rows := by
    simp [y]; exact fun m => l (Finset.mem_union_left _ m)

  let v := u.pair y dy
  obtain ⟨j,k',l'⟩ := P.fresh_finset (v.rows ∪ J) T
  let z := P.single T j k'
  have dz : Disjoint v.rows z.rows := by
    simp [z]; exact fun m => l' (Finset.mem_union_left _ m)
  let w := v.pair z dz
  have vw : v.rows ⊆ w.rows := by
    simp only [w, Pool.Word.rows_pair]; exact Finset.subset_union_left
  have uv : u.rows ⊆ v.rows := by
    simp only [v, Pool.Word.rows_pair]; exact Finset.subset_union_left
  refine ⟨w.rows,uv.trans vw,?_,fun R add mul => ?_⟩
  · simp [w,z,v,y,dis]
    exact ⟨fun m => l (Finset.mem_union_right _ m), fun m => l' (Finset.mem_union_right _ m)⟩
  rw [← hF.aid w]
  apply p (fun a => R (F.put w a))
  · intro a b x y; rw [hF.add]; exact add _ _ x y
  intro a b ar br
  have q : F.put v (f ▷ₐ y.obj) = F.put u f := by rw [hF.pair,hF.aid,mul_one]
  have t : F.put w (c.e ▷ₐ z.obj) = F.put v c.e := by rw [hF.pair,hF.aid,mul_one]
  rw [hF.seq,hF.seq]
  erw [t,←e,hF.seq,hF.seq,q]
  convert mul _ (mul_mem (hF.mem w b) (d.mono vw (hF.mem v h)))
      (s.mul.rat ((hF.pres w).rat_iff.mpr br.rat) ((hF.pres v).rat_iff.mpr hr))
    _ (mul_mem (d.mono vw (hF.mem v g)) (hF.mem w a))
    (s.mul.rat ((hF.pres v).rat_iff.mpr gr) ((hF.pres w).rat_iff.mpr ar.rat)) using 1
  simp only [mul_assoc]

end Frame
end Wires
end OAI.NumberTheory.Langlands.FundamentalCurve
