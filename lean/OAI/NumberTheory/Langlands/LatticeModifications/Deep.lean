module

public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesWindow
public import OAI.NumberTheory.Langlands.AG.GoodBounds
public import OAI.NumberTheory.Langlands.AG.ChowLocalization
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.Rep

/-! # Approximation from a high-codimension open -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Langlands
open Langlands.AG Space

variable {k : Type} [Field k] {A B X : Space k}

/-- Small-in-fibers certificate (one fiber over each rational point suffices). -/
@[expose] def Slim (s : Set B.Pt) (q : B ⟶ X) (m : ℤ) : Prop :=
  ∀ x : pt k ⟶ X, ∃ (Y : Space k) (v : Y ⟶ B), IsPullback v (toPt Y) q x ∧
    dimSet (ptMap v ⁻¹' s) ≤ dimBound m

variable [ChowBM k] [Biv (Space k)] [CycleAPI k]
  {q : B ⟶ X} {m : ℤ}

lemma Slim.bound [RatBoundAPI k] [Good (pt k)] {s : Set B.Pt} (h : Slim s q m)
    (hs : IsClosed s) (hq : BRep q) :
    RelBound DimLE (locus.incl s ≫ q) m := by
  have hp := CycleAPI.bproper_locus hs
  refine RatBoundAPI.bound (hp.rep.comp hq) ?_
  intro U _ x u r
  obtain ⟨Y,v,t,ht⟩ := h x
  have := hq t
  obtain ⟨a,z,-⟩ := split_pb r t
  have := z.mono_snd_of_mono
  refine dim_le_iff.mpr fun y => ?_
  rw [← dimCl_of_closedEmbedding (proper_pt (hp.base z)) y]
  refine (dimCl_le_dimSet ?_).trans ht
  change ptMap v (ptMap a y) ∈ s
  rw [← ptMap_comp,← z.w,ptMap_comp]
  exact locus.mem _

lemma grade_zero_dim [Good A] (hd : DimLE A m) {i} (hi : m < i) : grade A i = ⊥ := by
  refine grade_eq_bot (fun x e => ?_)
  have hle : dimBound (iDim x) ≤ dimBound m :=
    (dimBound_i x).le.trans ((dimCl_le_dim x).trans hd)
  subst i
  cases m with
  | ofNat n =>
    rw [iDim,dimBound_natCast] at hle
    have : iDim x ≤ (n : ℤ) := Int.ofNat_le.mpr (Nat.cast_le.mp hle)
    exact hi.not_ge this
  | negSucc n =>
    rw [dimBound_i] at hle
    exact WithBot.coe_ne_bot (le_bot_iff.mp hle)

omit [CycleAPI k]
variable [Orientation k] [FlatCyclesAPI k] [FlatAPI k] [ProjLineAPI k] [CycleRelAPI k]

lemma bij_open {f : A ⟶ B} (hf : OpenImm f) [Good A] [Good B]
    {g : X ⟶ B} [Mono g] (hg : BProper g)
    (rg : Set.range (ptMap g) = (Set.range (ptMap f))ᶜ)
    {i} (hz : grade X i = ⊥) :
    Set.BijOn (flatOp f).eval (grade B i) (grade A i) := by
  have := hg.rep.source
  have := hf.mono
  have hf := hf.bsmooth.flat
  have d (i) (x) (hx : x ∈ grade B i) : (flatOp f).eval x ∈ grade A i := by
    simpa using hf.degree.eval hx
  refine ⟨d i,fun x hx y hy e => ?_, fun y hy => ?_⟩
  · obtain ⟨z,hz',ez⟩ := (ch_localization_graded hf hg (injective_ptMap _) rg
      ((grade B i).sub_mem hx hy)).mp (by rw [map_sub,e,sub_self])
    rw [hz,Submodule.mem_bot] at hz'
    exact sub_eq_zero.mp (by rw [← ez,hz',map_zero])
  · obtain ⟨x,hx⟩ := flat_surjective hf y
    refine ⟨_,(CycleAPI.split B).proj_mem i x,?_⟩
    rw [(CycleAPI.split B).map_proj (CycleAPI.split A) _ d,hx,(CycleAPI.split A).proj_self hy]

variable [RatBoundAPI k] [Good (pt k)]

lemma approx_slim {f : A ⟶ B} (hf : OpenImm f)
    {α : Op q} {n N} (ha : α.Homotopy n)
    (h : Slim (Set.range (ptMap f))ᶜ q (-n-N)) :
    Windowed (f ≫ q) N := by
  have ho := hf.bsmooth
  have hs := hf.pt.isOpen_range.isClosed_compl
  refine ⟨_,_,ha.toStrong.thenAs ho.strong rfl,?_⟩
  intro T U _ x v p s d hd j hj
  obtain ⟨Y,b,c,t⟩ := obtain_pb q x
  obtain ⟨i,z,rfl⟩ := split_pb s t
  obtain ⟨Z,e,g,r⟩ := obtain_pb (locus.incl (Set.range (ptMap f))ᶜ) b
  have := ha.rep t
  have := ho.rep z
  have := r.mono_snd_of_mono
  have hg := (CycleAPI.bproper_locus hs).base r
  have := hg.rep.source
  have hz : grade Z (j - n) = ⊥ :=
    grade_zero_dim (h.bound hs ha.rep (r.paste_vert t) d hd) (by omega)
  have rg : Set.range (ptMap g) = (Set.range (ptMap i))ᶜ := by
    rw [r.flip.range_ptMap,z.flip.range_ptMap]
    rw [show Set.range (ptMap (locus.incl _)) = _ from range_ptMap_onSet _]
    rfl
  have e' : n + -(0 : ℕ) = n := by simp
  rw [e']
  have : GradeLaw (Space k) := ⟨fun X _ => CycleAPI.split X⟩
  refine ((bij_open (hf.base z) hg rg hz).comp (homo_bij ha t j)).congr (fun a _ => ?_)
  rw [Function.comp_apply,Op.thenAs_act _ _ ha.rep ho.rep t z rfl,← flatOp_base ho.flat z,
    Op.base_eval]

end OAI.NumberTheory.Langlands.LatticeModifications
