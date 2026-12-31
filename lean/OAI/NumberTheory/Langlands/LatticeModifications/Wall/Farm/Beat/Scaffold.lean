module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Beat.Heft
public import OAI.NumberTheory.Langlands.AG.DimAPI

/-!
# A finite scaffold

Choose points such that their closed equivariant hulls cover, and make
the same choice inside each hull on the boundary of the current band.
This also chooses all our proximity ideals and clipped notch-readers.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Beat
open _root_.CategoryTheory AG Space TopologicalSpace

lemma close_finitely {α : Type*} (step : α → Set α) (rank : α → ℕ)
    (less : ∀ x y, y ∈ step x → rank y < rank x) (hf : ∀ x, (step x).Finite)
    (T : Set α) (h : T.Finite) :
    ∃ U : Set α, U.Finite ∧ T ⊆ U ∧ ∀ x ∈ U, step x ⊆ U := by
  obtain ⟨n,hn⟩ := (h.image rank).bddAbove
  have lim : ∀ x ∈ T, rank x < n + 1 := fun x hx => Nat.lt_succ_of_le (hn ⟨x,hx,rfl⟩)
  clear hn
  generalize n + 1 = N at lim
  induction N generalizing T with
  | zero => exact ⟨T,h,.rfl,fun x hx => (Nat.not_lt_zero _ (lim x hx)).elim⟩
  | succ N ih =>
    obtain ⟨U,f,sub,u⟩ := ih (⋃ x ∈ T, step x) (h.biUnion fun x _ => hf x) (by
      intro y hy
      obtain ⟨x,hx,m⟩ := Set.mem_iUnion₂.mp hy
      exact (less x y m).trans_le (Nat.lt_succ_iff.mp (lim x hx)))
    refine ⟨T ∪ U,h.union f,Set.subset_union_left,fun x hx => ?_⟩
    intro y hy
    right
    exact hx.elim (fun a => sub (Set.mem_iUnion₂.mpr ⟨x,a,hy⟩)) (fun b => u x b hy)

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Farm O}
  {B I : Type*} [LinearOrder I] {l : Lace X.special.gd B I}


lemma seeds [ChartDimAPI R.k] (c : Charted X.special.space) {s : Set X.special.space.Pt}
    (hs : IsClosed s) :
    ∃ T : Set X.special.space.Pt, T.Finite ∧ T ⊆ s ∧
      ∀ y ∈ s, ∃ x ∈ T, y ∈ X.special.gd.hull {x} := by
  have := c.noetherian
  have := c.quasiSober
  obtain ⟨t,f,g,i,rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  choose a root using fun b : t =>
    QuasiSober.sober (i b.val b.property) (g b.val b.property)
  have : Finite t := f
  refine ⟨Set.range a, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨b,rfl⟩
    exact ⟨_,b.property,(root b).mem⟩
  · rintro y ⟨b,hb,m⟩
    refine ⟨_,Set.mem_range_self ⟨b,hb⟩,closure_minimal X.special.gd.subset_hull
      (X.special.gd.isClosed_hull _) ?_⟩
    rw [show closure _ = b from root ⟨b,hb⟩]; exact m

lemma stratum [Finite I] (v : l.Valid) (x : X.special.space.Pt) :
    ∃ i, x ∈ l.stratum i := by
  obtain ⟨i,hi,max⟩ := Set.Finite.exists_maximalFor id {i | x ∈ l.band i}
    (Set.toFinite _) (v.cover x)
  exact ⟨i,hi,fun j lt hj => lt.not_ge (max hj lt.le)⟩

/-- Branches before trimming. -/
structure Sprig (l : Lace X.special.gd B I) (r : X.Ladder) where
  count : ℕ
  root : Fin count → X.special.space.Pt
  idx : Fin count → I
  signature (k) : root k ∈ l.stratum (idx k)
  seeds (x : X.special.space.Pt) : ∃ k, x ∈ X.special.gd.hull {root k}
  beyond (k) (x) : x ∈ X.special.gd.hull {root k} →
    x ∈ l.band (idx k) \ l.stratum (idx k) →
    ∃ m, (idx k < idx m ∧ r.step (root m) < r.step (root k)) ∧
      x ∈ X.special.gd.hull {root m}

lemma sprig [ChartDimAPI R.k] [Finite I]
    (c : Charted X.special.space) (v : l.Valid) (r : X.Ladder) :
    Nonempty (Sprig l r) := by
  choose i hi using stratum v
  let A (x : X.special.space.Pt) :=
    X.special.gd.hull {x} ∩ ⋃ j, ⋃ (_ : i x < j), l.band j
  have cl x : IsClosed (A x) := (X.special.gd.isClosed_hull _).inter
    (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => v.closed j)
  have move (x y) (m : y ∈ A x) : i x < i y ∧ r.step y < r.step x := by
    obtain ⟨j,jx,jy⟩ := Set.mem_iUnion₂.mp m.2
    refine ⟨jx.trans_le (le_of_not_gt fun g => (hi y).2 j g jy), r.mono ?_⟩
    refine ⟨GD.hull_min (Set.singleton_subset_iff.mpr m.1)
      (X.special.gd.isClosed_hull _) (X.special.gd.stable_hull _), fun e => (hi x).2 j jx ?_⟩
    exact GD.hull_min (Set.singleton_subset_iff.mpr jy) (v.closed j) (v.stable j)
      (e (X.special.gd.mem_hull_singleton x))
  obtain ⟨T,f,_,s⟩ := seeds c isClosed_univ
  choose kids fk sub cov using fun x => seeds c (cl x)
  obtain ⟨U,g,w,e⟩ := close_finitely kids r.step
    (fun x y h => (move x y (sub x h)).2) fk T f
  have : Finite U := g
  obtain ⟨N,⟨F⟩⟩ := Finite.exists_equiv_fin U
  refine ⟨N,fun k => (F.symm k).val, fun k => i _,fun _ => hi _,?_,?_⟩
  · intro x
    obtain ⟨y,m,h⟩ := s x trivial
    exact ⟨F ⟨y,w m⟩, by rw [F.symm_apply_apply]; exact h⟩
  · intro k x hx z
    have m : x ∈ A (F.symm k).val := by
      refine ⟨hx, ?_⟩
      by_contra n
      exact z.2 ⟨z.1,fun j lt w => n (Set.mem_iUnion₂.mpr ⟨j,lt,w⟩)⟩
    obtain ⟨y,d,h⟩ := cov _ _ m
    refine ⟨F ⟨y,e _ (F.symm k).property d⟩,?_⟩
    rw [F.symm_apply_apply]
    exact ⟨move _ _ (sub _ d),h⟩

/-- Initial finite choices. -/
structure Scaffold (l : Lace X.special.gd B I) (r : X.Ladder) (a : X.Accent)
    extends Sprig l r where
  near : Fin count → QIdeal X.space
  pure k : a.Pure (near k)
  van k : (near k).vanishing = ptMap X.spIncl '' X.special.gd.hull {root k}
  hit : ∀ b i, Hit a _ (l.stamp b i)
  clear : X.ClearBase
  valid : l.Valid

lemma generate [ChartDimAPI R.k] [TinyAPI R.k] [Finite I] (c : X.ClearBase)
    (v : l.Valid) (r : X.Ladder) {a : X.Accent} (ha : a.Nice) :
    Nonempty (Scaffold l r a) := by
  obtain ⟨s⟩ := sprig c.special v r
  choose J p g using fun k => trim c ha
    (X.special.gd.isClosed_hull {s.root k}) (X.special.gd.stable_hull _)
  exact ⟨s,J,p,g,fun b i => (clip c ha (v.closed i) (v.stable i) (v.valid b i)).some,c,v⟩

namespace Scaffold
variable {a : X.Accent} {r : X.Ladder} (m : Scaffold l r a)

def loom (K : ℝ) : Loom X B I where
  count := m.count
  root := m.root
  F := ⟨r.d,m.idx,fun k => r.step (m.root k)⟩
  proximity := m.near
  reach z k := X.testVal (m.near k) z
  reed b i := (m.hit b i).reed
  x z b i := (m.hit b i).reed.eval z
  K := K

abbrev rate (l : Lace X.special.gd B I) b i := (l.stamp b i).rate

abbrev price (z) (b i) :=
  rate l b i * X.testVal (m.hit b i).J z
lemma hull (k) : X.special.gd.hull {m.root k} ⊆ l.band (m.idx k) :=
  GD.hull_min (Set.singleton_subset_iff.mpr (m.signature k).1)
    (m.valid.closed _) (m.valid.stable _)

lemma hit_van (b i) : (m.hit b i).J.vanishing =
    ptMap X.spIncl '' (l.band i \ l.stratum i) := by
  rw [(m.hit b i).vanishing, QC.Sec.zeroSet_eq, m.valid.nonvanishing,
    ← Set.preimage_compl, Set.image_preimage_eq_inter_range, range_red, Set.inter_comm]
  rfl

lemma vertical (b i) : Heft (m.hit b i).J :=
  ⟨(m.hit b i).large.fg,(m.hit b i).large.sub⟩

lemma vertical' (k) : Heft (m.near k) := ⟨(m.pure k).fg,(m.pure k).sub⟩

lemma frontier (b k) : (m.near k).vanishing ⊆ (m.hit b (m.idx k)).j.vanishing := by
  rw [m.van,Hit.small_vanishing]
  exact Set.image_mono (m.hull k)

end Scaffold
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Beat
