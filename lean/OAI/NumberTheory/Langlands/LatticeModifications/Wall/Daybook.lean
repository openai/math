module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WardenActual
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Cutlass

/-!
# Uniform finite representative actual labels across marking precisions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Rain MulOpposite Filter _root_.Topology Set

set_option autoImplicit false

variable {R : Roster} {S : Shape R} {D : Setting R}
variable {c : Clasp S} {O : Screen D S}

namespace Clasp
variable {U : Subgroup R.JAll} {α : Type} {k : D.Stone → α}

/-- For every inspector satisfying the clasp, readings factor through k
translated by some member of U. The subgroup can be **smaller** than c.U,
e.g. ker aim at partial markings. -/
def ReadingPattern (c : Clasp S) (O : Screen D S) (k : D.Stone → α)
    (U : Subgroup R.JAll) : Prop :=
  ∀ (P : Prism R.k) {i z}, c.rel P i z →
    ∃ j ∈ U, ∀ x y, k (op j • x) = k (op j • y) → O.reading.pick i x = O.reading.pick i y

/-- Actual d, viewed through pattern k up to U. -/
def daybook (k : D.Stone → α) (U : Subgroup R.JAll) (d : D.D) : Set α :=
  (fun j => k (op j • D.plaques.diagram d)) '' (U : Set R.JAll)

lemma daybook_reps (lc : IsLocallyConstant k) (U : Subgroup R.JAll) :
    ∃ s : Set D.D, s.Finite ∧ ∀ d, ∃ d' ∈ s, daybook k U d = daybook k U d' := by
  have fin : (range (daybook k U)).Finite := lc.range_finite.powerset.subset (by
    rintro _ ⟨d,rfl⟩ _ ⟨_,_,rfl⟩
    exact mem_range_self _)
  choose g hg using (show ∀ a : range (daybook k U), ∃ d, daybook k U d = a.val from fun a => a.2)
  have := fin.fintype
  exact ⟨_,finite_range g,fun d => ⟨_,mem_range_self _,(hg ⟨_,mem_range_self d⟩).symm⟩⟩

lemma ReadingPattern.actual (p : c.ReadingPattern O k U) (t : c.Turns) (u : U ≤ c.U)
    (e : (O.level : ℕ∞) ≤ c.l) {d d'} (a : daybook k U d ⊆ daybook k U d') :
    c.actualLocus O e d ⊆ c.actualLocus O e d' ∧
      ∀ B, c.actualStratum O e B d ⊆ c.actualStratum O e B d' := by
  have move {P y i} (s : c.Actual O e d P y i) :
      ∃ i', c.Actual O e d' P y i' ∧ i'.x = i.x := by
    obtain ⟨j,hj,f⟩ := p _ s.rel
    obtain ⟨v,hv,fv⟩ := a ⟨j,hj,rfl⟩
    refine ⟨(v * j⁻¹) • i, ⟨s.low,t _ _ _ s.rel _ (u (U.mul_mem hv (U.inv_mem hj))),?_⟩,rfl⟩
    rw [O.reading.shift]
    refine (f _ _ ?_).trans s.pick
    rw [← mul_smul,← op_mul,inv_mul_cancel_right]
    exact fv
  constructor
  · rintro _ ⟨P,y,i,s,rfl⟩
    exact ⟨_,_,_,(move s).choose_spec.1,rfl⟩
  · rintro B _ ⟨P,y,i,s,rfl,b⟩
    obtain ⟨_,s',q⟩ := move s
    exact ⟨_,_,_,s',rfl,by rwa [q]⟩

end Clasp

private lemma compactFamily {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {f : X × Y → Z} (h : IsLocallyConstant f) :
    IsLocallyConstant fun x y => f (x,y) := by
  refine (IsLocallyConstant.iff_eventually_eq ..).mpr fun x => ?_
  let g (p : X × Y) := f (x,p.2)
  have lc : IsLocallyConstant g :=
    h.comp_continuous (continuous_const.prodMk continuous_snd)
  have t := isClosedMap_fst_of_compactSpace.eventually_nhds_fiber (p := fun p => f p = g p) x (by
    rintro ⟨u,y⟩ (e : u = x); subst u
    filter_upwards [h.eventually_eq (x,y),lc.eventually_eq (x,y)] with _ e e' using e.trans e'.symm)
  exact t.mono fun a u => funext fun b => u (a,b) rfl

namespace Eon.Valid

variable {B : Set R.I} {q : Eon} {a : ℕ} (h : q.Valid (S.arrow B) a)

lemma ker_le_brooch : (R.aim B).ker ≤ h.brooch.U :=
  fun _ (e : R.aim B _ = 1) => show R.aim B _ ∈ (R.arrow B).keystone q.t from e.symm ▸ Subgroup.one_mem _

private lemma split_brooch {j} (hj : j ∈ h.brooch.U) :
    ∃ r ∈ (R.aim B).ker, ∃ v ∈ R.keystone q.t, j = r * v := by
  classical
  let v : R.JAll := fun i => if i ∈ B then j i else 1
  have eq : R.aim B v = R.aim B j := by
    funext i
    change v i.1 = j i.1
    exact ite_eq_left i.2
  refine ⟨j * v⁻¹,MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,eq,mul_inv_cancel]),
    v,(R.mem_keystone q.t).mpr fun i => ?_,(inv_mul_cancel_right ..).symm⟩
  by_cases m : i ∈ B
  · rw [show v i = j i from ite_eq_left m]
    exact ((R.arrow B).mem_keystone q.t).mp hj ⟨i,m⟩
  · rw [show v i = 1 from ite_eq_right m]
    exact Subgroup.one_mem _

/-- A single cameo around the radius-a markings gives a reading pattern that
works at every precision. Need only translate it in unmarked directions. -/
lemma brooch_pattern [R.Valid] (f : h.brooch.Cameo O) :
    ∃ (α : Type) (k : D.Stone → α), IsLocallyConstant k ∧
    ∀ {q' : Eon} (h' : q'.Valid (S.arrow B) a),
      h'.brooch.ReadingPattern O k (R.aim B).ker := by
  obtain ⟨α,k,lc,t⟩ := f
  have : CompactSpace (R.keystone q.t) :=
    isCompact_iff_compactSpace.mp (R.isCO_keystone q.t).isCompact
  let l (z : D.Stone × R.keystone q.t) := k (op z.2.val • z.1)
  have loc : IsLocallyConstant l :=
    lc.comp_continuous ((continuous_op.comp (continuous_subtype_val.comp continuous_snd)).smul continuous_fst)
  refine ⟨_,_,compactFamily loc,?_⟩
  intro q' h' P i z hz
  obtain ⟨_,p⟩ := h'.brooch_flip h hz
  obtain ⟨j,hj,g⟩ := t _ _ _ p
  obtain ⟨r,m,v,hv,rfl⟩ := h.split_brooch hj
  refine ⟨_,m,fun x y e => g _ _ ?_⟩
  rw [op_mul,mul_smul,mul_smul]
  exact congrFun e ⟨v,hv⟩

end Eon.Valid

lemma profile_high [R.Valid] {α : Type} {k : D.Stone → α} (lc : IsLocallyConstant k) :
    ∀ᶠ q in Eon.high, ∀ j ∈ R.keystone q.t, ∀ x, k (op j • x) = k x := by
  have fam : IsLocallyConstant (fun (j : R.JAll) x => k (op j • x)) :=
    compactFamily (f := fun z => k (op z.1 • z.2))
      (lc.comp_continuous ((continuous_op.comp continuous_fst).smul continuous_snd))
  filter_upwards [Roster.high_keystone (fam.eventually_eq 1)] with q h j hj x
  simpa using congrFun (h hj) x

lemma Eon.Valid.read_unmarked {B : Set R.I} {q : Eon} {a}
    (h : q.Valid (S.arrow B) a) {α : Type} {k : D.Stone → α}
    (stable : ∀ j ∈ R.keystone q.t, ∀ x, k (op j • x) = k x)
    (p : h.brooch.ReadingPattern O k (R.aim B).ker)
    {P i z} (hz : h.brooch.rel P i z)
    {j} (hj : j ∈ h.brooch.U) (x) :
    ∃ r ∈ (R.aim B).ker, O.reading.pick i (op r • x) = O.reading.pick i (op j • x) := by
  obtain ⟨u,hu,f⟩ := p _ hz
  obtain ⟨v,hv,t,ht,e⟩ := h.split_brooch (h.brooch.U.mul_mem hj (h.ker_le_brooch hu))
  refine ⟨_,mul_mem hv (inv_mem hu),f _ _ ?_⟩
  rw [← mul_smul,← mul_smul,← op_mul,← op_mul,inv_mul_cancel_right,e,op_mul,mul_smul,stable t ht]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
