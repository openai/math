module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.ColumnTest
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb.PlumbDepth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Frame
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns

/-! # Transfer column test to cylinder ring -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb

open scoped Ac
open Filter Topology

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable (W : Wires A k)

variable {W} {P : Pool W.Live} {d : Model k P} {s : Scores A d.R}
variable {F : W.Frame d}
variable {ι : Type} [Fintype ι]

section
variable (kF : F.Sound)
include kF

private theorem zip (w v : P.Word) (h) (g : ι → Mor w.obj w.obj)
    (a : ι → Mor (w.pair v h).obj (w.pair v h).obj) :
    F.put (w.pair v h) (∑ i, g i ▷ₐ v.obj ≫ₐ a i) =
      ∑ i, F.put (w.pair v h) (a i) * F.put w (g i) := by
  rw [show F.put (w.pair v h) = kF.putHom (w.pair v h) from rfl, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Wires.Frame.Sound.putHom_apply]
  rw [kF.seq]
  have e := kF.pair w v h (g i) (aid _)
  rw [kF.aid,mul_one] at e
  exact congrArg _ e

private theorem covers {w : P.Word} {g : ι → Mor w.obj w.obj}
    (hc : Covers W g) : LeftCover (fun i => F.put w (g i)) := by
  obtain ⟨Z,a,hz,ha⟩ := hc
  obtain ⟨i,p,k⟩ := P.fresh_finset w.rows ⟨Z,hz⟩
  let v := P.single _ i p
  have h : Disjoint w.rows v.rows := by simpa [v] using k
  refine ⟨fun i => F.put (w.pair v h) (a i), (zip kF w v h g a).symm.trans ?_⟩
  exact (congrArg _ ha).trans (kF.aid _)

private theorem unpack {x : d.R} {g a : ι → d.R} (hc : Scores.Column d x g a) :
    ∃ (w v : P.Word) (h : Disjoint w.rows v.rows)
      (y : Mor v.obj v.obj) (b : ι → Mor w.obj w.obj)
      (u : ι → Mor (w.pair v h).obj (w.pair v h).obj),
      F.put v y = x ∧ (fun i => F.put w (b i)) = g ∧
      (fun i => F.put (w.pair v h) (u i)) = a ∧ Eqn W y b u := by
  classical
  obtain ⟨S,T,dj,xS,gT⟩ := hc.disjoint
  choose t at' using fun i => d.cover (a i)
  let R := Finset.univ.biUnion t
  obtain ⟨v,rfl⟩ := P.exists_word S
  obtain ⟨w,we⟩ := P.exists_word (T ∪ (R \ v.rows))
  have h : Disjoint w.rows v.rows := by
    rw [we,Finset.disjoint_union_left]
    exact ⟨dj.symm,Finset.sdiff_disjoint⟩
  have in1 : T ⊆ w.rows := we ▸ Finset.subset_union_left
  have in2 : R ⊆ (w.pair v h).rows := by
    rw [Pool.Word.rows_pair,we,Finset.union_assoc,Finset.sdiff_union_self_eq_union]
    exact Finset.subset_union_left.trans Finset.subset_union_right
  obtain ⟨y,hy⟩ := kF.exists_put v xS
  choose b hb using fun i => kF.exists_put w (d.mono in1 (gT i))
  choose u hu using fun i => kF.exists_put (w.pair v h) (d.mono
    ((Finset.subset_biUnion_of_mem t (Finset.mem_univ i)).trans in2) (at' i))
  refine ⟨w,v,h,y,b,u,hy,funext hb,funext hu,?_⟩
  apply kF.inj (w.pair v h)
  refine (kF.pair w v h (aid _) y).trans (Eq.trans ?_ (zip kF w v h b u).symm)
  simp only [hb,hu,kF.aid,one_mul,hy,hc.eqn]

end

variable [s.Play d]

private theorem strict {x : d.R} {g a : ι → d.R}
    (hc : Scores.Column d x g a) {p}
    (h : ∀ i, s.StrictAt p (g i) ∧ s.StrictAt p (a i)) : s.StrictAt p x := by
  classical
  rw [hc.eqn]
  generalize (Finset.univ : Finset ι) = u
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact s.strictAt_zero _
  | insert i _ hi ih =>
    rw [Finset.sum_insert hi]
    exact (s.mul.strictAt (h i).2 (h i).1).add ih

public theorem test [W.Laws] [W.Regular] (kF : F.Good s)
    (H : Fathom W) : Scores.ColumnTest d s where
  column_zero hc hg hn := by
    obtain ⟨w,v,h,y,b,u,rfl,rfl,rfl,e⟩ := unpack kF.toSound hc
    rw [zero H e (fun i => (kF.pres w).clear_iff.mp (hg i)) (mt (covers kF.toSound) hn)]
    exact kF.toSound.zero _
  column_depth {ι} _ {_ _ _} hc p hp hn := by
    obtain ⟨w,v,h,y,b,u,rfl,rfl,rfl,e⟩ := unpack kF.toSound hc
    have at' {q} (k : ∀ i, s.StrictAt (A.inc q) (F.put w (b i)) ∧
        s.StrictAt (A.inc q) (F.put (w.pair v h) (u i))) : At W y b u q :=
      ⟨(kF.pres v).strictAt_iff.mp (strict hc k),
        fun i => (kF.pres _).strictAt_iff.mp (k i).1,
        fun i => (kF.pres _).strictAt_iff.mp (k i).2⟩
    rw [show (fun i => s.tan (A.inc p) (F.put w (b i))) =
      fun i => F.put w (W.score.tan (A.inc p) (b i)) from
      funext fun i => (kF.pres _).tan ((at' hp).2.1 i)] at hn
    obtain ⟨r,hr,k⟩ := positive H (Wires.word_pos v) e (at' hp) (mt (covers kF.toSound) hn)
    refine ⟨_,hr, ?_⟩
    filter_upwards [k] with q hq
    intro kq
    rw [(kF.pres v).depth _ (at' hp).1.rat]
    exact hq (at' kq)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb

