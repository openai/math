module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Track
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chorus
public import OAI.NumberTheory.Langlands.FRep.TraceDefs
import OAI.NumberTheory.Langlands.FRep.FRepFactors
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.GlobalBasic

/-!
# Breaking down a weighted family into distinct simples
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction

open _root_.Filter

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {p : ℕ} [Fact p.Prime]

variable {I J : Type} [Fintype I] [Fintype J]

open FRep

def listen (c : Chorus (QpBar p) (AbsGal F) I) : Track p F :=
  .all fun v => c.char v.aFrob

structure Clear (c : Chorus (QpBar p) (AbsGal F) I) : Prop where
  cont (i) : (c.V i).IsContinuous
  fin (i) : (c.V i).FinitelyRamified
  simple (i) : (c.V i).Simple
  distinct : Pairwise fun i j => ¬ (c.V i).Iso (c.V j)
  ne (i) : c.a i ≠ 0

variable (c : Chorus (QpBar p) (AbsGal F) I)

def entry (W : FRep (QpBar p) (AbsGal F)) :=
  ∑ i, c.a i * W.homDim (c.V i)

structure Breakdown (z : Chorus (QpBar p) (AbsGal F) J) : Prop extends Clear z where
  eq : c.char = z.char
  weight (j) : entry c (z.V j) = z.a j
  cover (W : FRep (QpBar p) (AbsGal F)) : W.Simple → entry c W ≠ 0 → ∃ j, W.Iso (z.V j)

omit [NumberField F] in
lemma entry_congr {W W' : FRep (QpBar p) (AbsGal F)}
    (e : W.Iso W') : entry c W = entry c W' := by
  unfold entry
  exact Finset.sum_congr rfl fun i _ => by rw [e.homDim (.refl (c.V i))]

omit [NumberField F] in
private lemma expand (X : FRep (QpBar p) (AbsGal F)) (h : X.Semisimple)
    (s : Finset (Irr (QpBar p) (AbsGal F))) (sub : ∀ j ∈ X.factors, j ∈ s)
    (g : AbsGal F) :
    X.char g = ∑ j ∈ s, j.out.homDim X * j.out.char g := by
  classical
  rw [char_eq_sum_factors,Finset.sum_multiset_map_count,Finset.sum_apply]
  simp only [Pi.smul_apply,nsmul_eq_mul,← h.count_eq_homDim]
  refine Finset.sum_subset (fun j e => sub j (Multiset.mem_toFinset.mp e)) ?_
  intro j _ n
  rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at n
  rw [n,Nat.cast_zero,zero_mul]

theorem breakdown (h : ∀ i, (c.V i).TraceOK) :
    ∃ (L : Type) (_ : Fintype L) (z : Chorus (QpBar p) (AbsGal F) L), Breakdown c z := by
  classical
  let s := Finset.univ.biUnion fun i => (c.V i).factors.toFinset
  have sub (i j) (e : j ∈ (c.V i).factors) : j ∈ s :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Multiset.mem_toFinset.mpr e⟩
  let t := s.filter fun j => entry c j.out ≠ 0
  have appears (j : Irr (QpBar p) (AbsGal F)) (e : entry c j.out ≠ 0) :
      ∃ i, j ∈ (c.V i).factors := by
    by_contra! n
    apply e
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← (h i).semisimple.count_eq_homDim,Multiset.count_eq_zero.mpr (n i),Nat.cast_zero,mul_zero]
  have ne (j : t) : entry c j.val.out ≠ 0 := (Finset.mem_filter.mp j.property).2
  refine ⟨t,inferInstance,⟨fun j => j.val.out,fun j => entry c j.val.out⟩,
    ⟨?_,?_,fun j => j.val.simple,?_,ne⟩,?_,fun _ => rfl,?_⟩
  · intro j
    obtain ⟨i,hi⟩ := appears _ (ne j)
    exact (h i).isContinuous.of_subquotient ((mem_factors ..).mp hi)
  · intro j
    obtain ⟨i,hi⟩ := appears _ (ne j)
    exact (h i).finitelyRamified.of_subquotient ((mem_factors ..).mp hi)
  · intro i j n e
    exact n (Subtype.ext (Subtype.ext
      (i.val.cl_out.symm.trans (e.cl.trans j.val.cl_out))))
  · funext g
    unfold Chorus.char
    calc
      _ = ∑ j ∈ s, entry c j.out * j.out.char g := by
        simp only [fun i => expand _ (h i).semisimple s (sub i), Finset.mul_sum,
          entry,Finset.sum_mul,mul_assoc]
        rw [Finset.sum_comm]
      _ = ∑ j ∈ t, entry c j.out * j.out.char g := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
        intro j hj n
        have : entry c j.out = 0 := not_not.mp fun e => n (Finset.mem_filter.mpr ⟨hj,e⟩)
        rw [this,zero_mul]
      _ = _ := (t.sum_attach _).symm
  · intro W hw e
    let j := W.irr hw
    have w : j.out.Iso W := W.out_cl
    have d : entry c j.out ≠ 0 := (entry_congr c w).trans_ne e
    obtain ⟨i,hi⟩ := appears _ d
    exact ⟨⟨j,Finset.mem_filter.mpr ⟨sub _ _ hi,d⟩⟩,w.symm⟩

/-- Main core output needed for both DF and first-trace criteria. -/
class Detection [PeriodRings] : Prop where
  signal {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {I : Type} [Fintype I] {c : Chorus (QpBar p) (AbsGal F) I}
    (hc : Clear c) (i : I) {W : FRep (QpBar p) (AbsGal F)}
    (hw : W.Iso (c.V i)) :
    Signal (listen c) W

variable {c} {z : Chorus (QpBar p) (AbsGal F) J}

lemma Breakdown.listen_eq (b : Breakdown c z) : listen c = listen z := by
  unfold listen
  rw [b.eq]

theorem detect [PeriodRings] [Detection]
    (h : ∀ i, (c.V i).TraceOK)
    (W : FRep (QpBar p) (AbsGal F)) (hw : W.Simple) (e : entry c W ≠ 0) :
    Signal (listen c) W := by
  obtain ⟨L,_,z,b⟩ := breakdown c h
  obtain ⟨j,we⟩ := b.cover W hw e
  rw [b.listen_eq]
  exact Detection.signal b.toClear j we

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction
