module
public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Trials
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Modulus
import OAI.NumberTheory.Langlands.Length.LengthBipro

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.Freight
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Paint

/-!
# Stamped winter freight
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

open Supply Filter


open PIT Quilt
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I} {U : UFrame I}
variable {x y : Post M} {h k : I → Tokens} {δ ε : I → Grade} {v w : I → Qty} {r : I → ℝ}

abbrev dues (h : I → Tokens) := fun i => deg (h i)

structure Young (s : Station I) (x : Post M) (h : I → Tokens) (μ : Stamp M) : Prop where
  normal : μ.Normal s
  payload : Cargo s x h (dues μ.text) 0 (s.unit μ.mark)
  before : s.Before h μ.text

namespace Young

variable {μ : Stamp M}

lemma test {F : Face} {K : Kit} {X : Tokens} {R T : ℝ} {m : Marker}
    (a : Box F K R X) (l : R ≤ T)
    (b : m.For F) (v : m.word ⊆ K.tokens) (f : K.Before X m.word) :
    TestWord F K T (X ∪ m.word) m := by
  have w : (X ∪ m.word).width = X.width := by
    rw [Tokens.width_union f.disjoint, Marker.width, add_zero]
  refine ⟨⟨Finset.union_subset a.valid v,a.fits.union b.2.2,by rw [w]; exact a.supp,
    by rw [w]; exact a.nonneg,fun c => ?_⟩,?_,b.1⟩
  · rw [Tokens.widthR,w]; exact (a.bound c).trans l
  · exact f.marked

lemma terms (a : Young s x h μ) :
    ∃ T, ∀ᶠ i in s.U.f, weight M x i * s.unit μ.mark i ≤ T ∧
      ∀ j, ∃ Y : Tokens, ((x i).term j).g = deg Y ∧
        TestWord s.F (s.K i) T Y (μ.mark i) ∧ Y ⊆ h i ∪ μ.text i := by
  obtain ⟨R,e⟩ := a.payload.boxes
  obtain ⟨S,u⟩ := a.payload.mass
  refine ⟨max R S,?_⟩
  filter_upwards [a.before, e,u,a.normal.mark,a.normal.allowed.valid] with i b e u m v
  refine ⟨u.trans (le_max_right ..),fun j => ?_⟩
  obtain ⟨X,n,g,o⟩ := e j
  have f := b.mono n (le_refl _)
  exact ⟨_,(deg_union f.disjoint).trans g |>.symm, test o (le_max_left ..) m.1 v f,
    Finset.union_subset_union n le_rfl⟩

lemma context {z} (a : Young s x h μ) (f : Air s y k z)
    (d : Apart s k h) (b : s.Before k μ.text) :
    Filler.Context s y x := by
  obtain ⟨T,e⟩ := a.terms
  refine ⟨T,μ.mark,?_⟩
  filter_upwards [f.path.use, e,d,b] with i u p d b
  refine ⟨fun j => ?_, b.mono u le_rfl,p.1⟩
  obtain ⟨X,g,o,n⟩ := p.2 j
  exact ⟨X,g,o,(Finset.disjoint_union_right.mpr ⟨d,b.disjoint⟩).symm.mono n u⟩

end Young

structure Bright (s : Station I) (v : Viewer M) : Prop where
  aboard : Aboard s v.lamp
  bal : ∀ i, (v.lamp i).Balanced

lemma Young.clear {μ} (a : Young s x h μ) {v : Viewer M}
    (b : Bright s v) : Quilt.Clear s.U v x := by
  obtain ⟨T,u⟩ := a.terms
  obtain ⟨C,h,k⟩ := b.aboard.positive.choose_spec.rank_bound T
  refine ⟨C*T,?_⟩
  filter_upwards [u,k] with i p k
  apply le_trans _ (mul_le_mul_of_nonneg_left p.1 h.le)
  change len _ ((v.lamp i).eye.eval ((x i).val (M.R i))) ≤ _
  rw [Pkt.val,(len _).iso ((v.lamp i).eye.eval.biproIso _),(len _).apply_bipro]
  rw [weight, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨Y,g,o,-⟩ := p.2 j
  rw [Bench.Eye.len_eval,(b.bal i).scale, one_mul, Atom.val, Bench.rank_tensor, g,
    mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (k _ _ o) (Bench.rank_nonneg ..)

lemma Air.feathery (a : Air s x h 0) : Filler.Feathery s x := by
  refine ⟨?_,a.wt⟩
  filter_upwards [a.path.term, a.path.patch.1.valid, a.path.patch.1.fits] with i p v f j
  obtain ⟨Y,n,g,w⟩ := p j
  rw [Pi.zero_apply,add_zero] at g
  exact ⟨Y,g.symm,n.trans v,f.mono n,w⟩


lemma Bright.live {v : Viewer M} (b : Bright s v) (i) : Console.Live (v.lamp i).eye :=
  let h := b.bal i
  ⟨h.scale,h.rich,h.roof,h.runs⟩

lemma cost_eq {B : Bench} {p : Lamp B} (h : p.Balanced) :
    p.cost = Console.cost p.eye := by
  unfold Lamp.cost Console.cost
  congr 1
  funext X Y f
  rw [Lamp.short,Lamp.deep,h.dark,h.factor,h.unit,Bench.Eye.cost,h.scale,
    div_one,div_one,one_mul]
  exact (len p.C).rk_seq_monic _ (Mor.monic_iff_ker.mpr (by simp))

lemma Bright.positive {v : Viewer M} (b : Bright s v) :
    ∃ f, Positive s.U s.K s.F s.s M.book (fun i => Console.cost (v.lamp i).eye) f := by
  have e : (fun i => (v.lamp i).cost) = _ := funext fun i => cost_eq (b.bal i)
  rw [← e]
  exact b.aboard.positive

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow
