module

public import OAI.NumberTheory.Langlands.WallPolicy
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus

/-!
# Generated shades and avoiding closed sets
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG


open _root_.CategoryTheory Set QC

variable {k : Type} [Field k]
variable {X Y : Space k} {G : GD X} {H : GD Y}
  {f : Y ⟶ X} {L M : EPicR G} {U V : Set X.Pt}

/-- Generation on U by global sections of powers. -/
def Glow (L : EPicR G) (U : Set X.Pt) : Prop :=
  ∀ x ∈ U, ∃ W, L.Shade W ∧ x ∈ W

structure GlowAll (L : EPicR G) : Prop where
  rational : RealCoeff.Rational L
  lit : Glow L univ

namespace Glow

lemma mono (h : Glow L U) (g : V ⊆ U) : Glow L V := fun x hx => h x (g hx)

lemma empty (L : EPicR G) : Glow L ∅ := fun _ hx => hx.elim

lemma of_shade (h : L.Shade U) : Glow L U := fun _ hx => ⟨U,h,hx⟩

lemma add (h : Glow L U) (g : Glow M V) : Glow (L+M) (U ∩ V) := by
  intro x hx
  obtain ⟨W,r,hxw⟩ := h x hx.1
  obtain ⟨W',r',hxw'⟩ := g x hx.2
  exact ⟨_,r.add r',hxw,hxw'⟩

lemma weakAt (h : Glow L U) {x} (hx : x ∈ U) : L ∈ G.weakAt x := by
  obtain ⟨_,r,hx⟩ := h x hx
  exact r.weakAt hx

lemma pull (h : Glow L U) (F : H.Map G f) :
    Glow (EPicR.pull F L) (Space.ptMap f ⁻¹' U) := by
  intro x hx
  obtain ⟨_,r,hx⟩ := h _ hx
  exact ⟨_,r.pull F,hx⟩

end Glow

lemma pull_rational (r : RealCoeff.Rational L) (F : H.Map G f) :
    RealCoeff.Rational (EPicR.pull F L) := by
  obtain ⟨n,hn,l,e⟩ := r
  exact ⟨_,hn,_,by rw [← map_nsmul,e,EPicR.pull_of]⟩

lemma GlowAll.pull (h : GlowAll L) (F : H.Map G f) :
    GlowAll (EPicR.pull F L) :=
  ⟨pull_rational h.rational F,h.lit.pull F⟩

section Avoid
variable {N : QC X} {s t : N.Sec} {x : X.Pt}

private lemma smul_locus (s : N.Sec) (r : k) :
    (r • s).nonvanishing ⊆ s.nonvanishing := by
  rintro x ⟨A,y,q,h,d,ne⟩
  rw [Sec.eval_smul,map_smul] at ne
  exact ⟨A,y,q,h,d,fun e => ne (q.asIdeal.smul_mem _ e)⟩

private lemma plus_locus (hs : x ∉ s.nonvanishing) (ht : x ∉ t.nonvanishing) :
    x ∉ (s+t).nonvanishing := fun hx => hs ((Sec.mem_nonvanishing_add_of_not ht).mp hx)

private lemma diff_locus (hs : x ∉ s.nonvanishing) (ht : x ∉ t.nonvanishing) :
    x ∉ (s-t).nonvanishing := by
  rw [sub_eq_add_neg, ← neg_one_smul k t]
  exact plus_locus hs (fun hx => ht (smul_locus _ _ hx))

private lemma hit (hx : x ∈ s.nonvanishing ∪ t.nonvanishing) :
    ∀ᶠ r : k in cofinite, x ∈ (s + r • t).nonvanishing := by
  apply Set.Subsingleton.finite
  intro a ha b hb
  by_contra ne
  have d := diff_locus ha hb
  rw [add_sub_add_left_eq_sub, ← sub_smul] at d
  have ht : x ∉ t.nonvanishing := by
    intro g
    exact d (smul_locus _ (a-b)⁻¹ (by rwa [inv_smul_smul₀ (sub_ne_zero.mpr ne)]))
  exact ha ((Sec.mem_nonvanishing_add_of_not (fun g => ht (smul_locus t a g))).mpr
    (hx.resolve_right ht))

variable [Infinite k]

lemma fuse_cut {Z : Set X.Pt} (fin : Z.Finite) {l : EPic G}
    (cu : l.Cut U) (cv : l.Cut V) (h : Z ⊆ U ∪ V) :
    ∃ W, l.Cut W ∧ Z ⊆ W := by
  obtain ⟨L,rfl,s,hs,rfl⟩ := cu
  obtain ⟨t,ht,rfl⟩ := EPic.cut_cls.mp cv
  have ev : ∀ᶠ r : k in cofinite, ∀ x ∈ Z, x ∈ (s + r • t).nonvanishing :=
    (eventually_all_finite fin).mpr (fun _ hx => hit (h hx))
  obtain ⟨r,g⟩ := ev.exists
  refine ⟨_,EPic.cut_cls.mpr ⟨s + r • t,?_,rfl⟩,fun x => g x⟩
  intro A x y a e
  rw [Sec.eval_add,Sec.eval_add,Sec.eval_smul,Sec.eval_smul,map_add,map_smul,hs e,ht e]


lemma fuse_shade {Z : Set X.Pt} (fin : Z.Finite)
    (cu : L.Shade U) (cv : L.Shade V) (h : Z ⊆ U ∪ V) :
    ∃ W, L.Shade W ∧ Z ⊆ W := by
  obtain ⟨n,hn,l,e,u⟩ := cu
  rw [← EPicR.Shade.nsmul_iff hn,e,EPicR.shade_of] at cv
  obtain ⟨m,hm,v⟩ := cv
  obtain ⟨W,c,sub⟩ := fuse_cut fin (u.smul hm) v h
  refine ⟨W,?_,sub⟩
  rw [← EPicR.Shade.nsmul_iff hn,e,EPicR.shade_of]
  exact ⟨_,hm,c⟩

lemma GlowAll.avoid (h : GlowAll L) {Z : Set X.Pt} (fin : Z.Finite) :
    ∃ W, L.Shade W ∧ Z ⊆ W := by
  induction Z, fin using Set.Finite.induction_on with
  | empty => exact ⟨_,.empty h.rational,subset_rfl⟩
  | @insert x Z _ fin ih =>
    obtain ⟨U,cu,hx⟩ := h.lit x (mem_univ x)
    obtain ⟨V,cv,sub⟩ := ih
    exact fuse_shade (fin.insert x) cu cv
      (insert_subset_iff.mpr ⟨Or.inl hx,sub.trans subset_union_right⟩)

end Avoid


open TopologicalSpace

variable [NoetherianSpace X.Pt] [QuasiSober X.Pt]

lemma heads (G : GD X) {Z : Set X.Pt} (h : IsClosed Z) :
    ∃ T : Set X.Pt, T.Finite ∧ T ⊆ Z ∧ ∀ x ∈ Z, ∃ y ∈ T, G.hull {x} ⊆ G.hull {y} := by
  obtain ⟨S,fin,c,r,rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible h
  have := fin.fintype
  let y (i : S) := (r i i.2).genericPoint
  have e (i : S) : closure {y i} = i.val :=
    (r i i.2).isGenericPoint_genericPoint (c i i.2)
  refine ⟨range y,finite_range y,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,i.2,by rw [← e]; exact subset_closure rfl⟩
  · rintro x ⟨z,hz,hx⟩
    let i : S := ⟨z,hz⟩
    have hx' : x ∈ G.hull {y i} :=
      closure_minimal G.subset_hull (G.isClosed_hull _) (by rwa [e])
    exact ⟨_,mem_range_self i,GD.hull_min (singleton_subset_iff.mpr hx')
      (G.isClosed_hull _) (G.stable_hull _)⟩

variable [Infinite k]

lemma bouquet {α : Type*} [Finite α] {P : α → EPicR G} (glow : ∀ j, GlowAll (P j))
    {d n : ℕ} (short : G.Short d) (hn : d < n) :
    ∃ U : Fin n → α → Set X.Pt, (∀ i j, (P j).Shade (U i j)) ∧
      ∀ x, ∃ i, ∀ j, x ∈ U i j := by
  obtain ⟨rank,b,lt⟩ := short
  suffices h : ∀ m {Z}, IsClosed Z → (∀ x ∈ Z, rank x < m) →
      ∃ U : Fin m → α → Set X.Pt, (∀ i j, (P j).Shade (U i j)) ∧
        ∀ x ∈ Z, ∃ i, ∀ j, x ∈ U i j by
    simpa using h n isClosed_univ (fun x _ => (b x).trans_lt hn)
  intro m
  induction m with
  | zero => exact fun _ mm => ⟨Fin.elim0,fun i => i.elim0,fun x hx => (Nat.not_lt_zero _ (mm x hx)).elim⟩
  | succ m ih =>
    intro Z c mm
    obtain ⟨T,fin,sub,gen⟩ := heads G c
    choose V s contains using fun j => (glow j).avoid fin
    have c' : IsClosed (Z \ ⋂ j, V j) :=
      c.sdiff (isOpen_iInter_of_finite (fun j => (s j).isOpen))
    have m' : ∀ x ∈ Z \ ⋂ j, V j, rank x < m := by
      rintro x ⟨hx,h⟩
      obtain ⟨y,hy,g⟩ := gen x hx
      refine (lt (lt_of_le_not_ge g ?_)).trans_le (Nat.lt_succ_iff.mp (mm y (sub hy)))
      intro ge
      apply h
      refine mem_iInter.mpr fun j => by_contradiction fun hj => ?_
      exact GD.hull_min (singleton_subset_iff.mpr hj) (s j).isOpen.isClosed_compl
        (s j).stable.compl (ge (G.mem_hull_singleton y)) (contains j hy)
    obtain ⟨U,t,cov⟩ := ih c' m'
    refine ⟨Fin.cons V U,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact s
      | succ i => simpa using t i
    · intro x hx
      by_cases h : x ∈ ⋂ j, V j
      · exact ⟨0,mem_iInter.mp h⟩
      · obtain ⟨i,r⟩ := cov x ⟨hx,h⟩
        exact ⟨i.succ,by simpa using r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
