module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Lagoon.Keeps
public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Yield
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Azur

/-!
# Gate and completion tolls

Frozen tick data for sibling-style mixed fees: grain names have varying
arity; the completion auxiliaries are still assessed on the old weave.
A single depth of bounds works because we always complete from a principal
part; no amplification by previously inserted dust.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

namespace Lagoon
open Supply Vacuum Finset Filter Dust
open scoped Topology

open Strings

/-- A uniform setup. R is a bound for bases (plain), C for fees
and H is a bound for completion heights. C can grow on successive ticks;
H does not have to. -/
structure Delta where
  R : ℝ
  C : ℝ
  H : ℝ
  ε : ℝ
  ξ : ℝ
  rpos : 0 < R
  cpos : 0 < C
  hpos : 0 < H
  epos : 0 < ε
  xpos : 0 < ξ
  t : Tune
  old : Tune

namespace Delta
variable (p : Delta)

def wall : ℝ := p.R+2*p.H+p.C

lemma covers : p.R ≤ p.wall ∧ p.C ≤ p.wall ∧
    2*p.H ≤ p.wall ∧ p.R+p.C ≤ p.wall := by
  unfold wall
  have := p.rpos; have := p.cpos; have := p.hpos
  constructor; · linarith
  constructor; · linarith
  constructor <;> linarith

lemma pos : 0 < p.wall := p.rpos.trans_le p.covers.1

def limit (δ : ℝ) := min p.wall (p.t.grain p.wall p.ε δ)

lemma limit_pos {δ} (h : 0 < δ) : 0 < p.limit δ :=
  lt_min p.pos (p.t.pos _ _ _ p.pos p.epos h).1

abbrev n := p.old.size

end Delta

structure Tow (p : Delta) (T : Tray) (F : Face) (ar : Badges → ℕ+)
    (s : ℕ) (x : Badge) (L : Face) (d : Cell Badge) where
  price : ℝ
  δ : ℝ
  t : Tuning
  fee : Fee (T.shelf F) s L d price t
  matches_ar : ∀ Y ∈ d.G, t.arity Y = ar Y
  cap : price ≤ p.C
  excess : price - t.debt d.G ≤ p.ξ
  slack : δ ≤ price - t.debt d.G
  pos : 0 < δ
  thin : ∀ Y ∈ d.G, t.width Y ≤ p.limit δ
  below : Below T x d.A

variable {p : Delta} {T : Tray} {F : Face} {ar : Badges → ℕ+}
  {s : ℕ} {x : Badge} {L : Face} {d : Cell Badge} {Y Z : Badges}

structure Fresh (L : Face) (d : Cell Badge) (Y : Badges) : Prop where
  face : Y.face ⊆ L
  disj : Disjoint Y d.A
  grains : ∀ j ∈ d.G, Disjoint Y j

lemma Fresh.union (a : Fresh L d Y) (b : Fresh L d Z) : Fresh L d (Y ∪ Z) :=
  ⟨by rw [face_union]; exact union_subset a.face b.face,
    disjoint_union_left.mpr ⟨a.disj,b.disj⟩,fun _ y =>
      disjoint_union_left.mpr ⟨a.grains _ y,b.grains _ y⟩⟩

namespace Tow
variable (v : Tow p T F ar s x L d)

include v

lemma fits : d.Fits T.badges :=
  ⟨v.fee.base.sub,fun _ y => mem_powerset.mpr (v.fee.each _ y).sub,v.fee.disj _⟩

lemma upto : UpTo p.C d.A := by
  intro _
  rw [v.fee.width_base]
  exact ray_le v.cap p.cpos.le _

structure Pool (v : Tow p T F ar s x L d) (Y : Badges) : Prop
    extends Fresh L d Y where
  hit : Hit T F s x Y
  upto : UpTo p.wall Y

variable {v}

lemma Pool.appends (h : v.Pool Y) : (T.shelf F).Appends L d Y :=
  ⟨h.disj,h.grains,h.hit.lags v.below,h.face⟩

lemma Pool.central (h : v.Pool Y) : Hit T F s x (Y ∪ d.A) :=
  h.hit.add v.below

lemma Pool.fits (h : v.Pool Y) : (raised Y d).Fits T.badges :=
  ⟨h.central.sub,v.fits.grains,fun z =>
    disjoint_union_left.mpr ⟨h.grains _ z,v.fits.apart z⟩⟩

lemma Pool.fee (h : v.Pool Y) {m} (e : width Y = ray L m) (n : 0 ≤ m) :
    Fee (T.shelf F) s L (raised Y d) (m + v.price) v.t := by
  refine ⟨h.central.toUnary,v.fee.slots,?_,v.fee.grains,v.fee.each,v.fee.width_grains,?_,
    fun _ y => h.fits.apart y,
    v.fee.pairs,v.fee.grain_pos,v.fee.surplus.trans_le (le_add_of_nonneg_left n)⟩
  · change width (Y ∪ d.A) = _
    rw [width_union h.disj,e,v.fee.width_base,ray_add]
  · intro _ y _ z
    obtain ⟨_,b,g⟩ := v.fee.lags _ y _ z
    exact ⟨_,mem_union_right _ b,g⟩

structure Spout (v : Tow p T F ar s x L d) (Z : Badges)
    (j : Fin p.n → Badges) : Prop extends v.Pool Z where
  low : ∀ i, Below T x (j i)
  j_face : ∀ i, (j i).face = L
  fresh : ∀ i, Fresh L d (j i)
  dis : ∀ i, Disjoint Z (j i)
  pairs : Pairwise (Function.onFun Disjoint j)
  level : ∀ i, width (Z ∪ j i) = ray L (tower Z)
  bound : (tower Z : ℝ) ≤ p.H

namespace Spout
variable {j : Fin p.n → Badges} (g : v.Spout Z j)
include g

lemma unary (i) : (T.shelf F).Unary s (j i) :=
  ⟨(g.low i).valid,v.fee.base.active,by rw [←slots_face,g.j_face]; exact v.fee.slots⟩

lemma square : (T.shelf F).Square s Z j := by
  refine ⟨g.hit.toUnary,g.unary,fun i => g.hit.lags (g.low i),g.dis,g.pairs,
    fun i => by rw [g.j_face]; exact g.face,?_⟩
  intro i k
  have e := (g.level i).trans (g.level k).symm
  rw [width_union (g.dis i),width_union (g.dis k),add_right_inj] at e
  exact funext fun z => Rat.cast_injective (α:=ℝ) (congr_fun e z)

lemma top (i) : UpTo p.H (Z ∪ j i) := by
  intro _; rw [g.level]
  exact ray_le g.bound p.hpos.le _

lemma single (i) : v.Pool (Z ∪ j i) :=
  ⟨g.toFresh.union (g.fresh i),g.hit.add (g.low i),
    (g.top i).mono (by linarith [p.hpos,p.covers.2.2.1])⟩

lemma double {i k} (n : i ≠ k) : v.Pool (Z ∪ j i ∪ j k) :=
  ⟨(g.single i).toFresh.union (g.fresh k),(g.single i).hit.add (g.low k),
    ((g.top i).union ((g.top k).sub subset_union_right)
      (disjoint_union_left.mpr ⟨g.dis k,g.pairs n⟩)).mono
        (by simpa only [two_mul] using p.covers.2.2.1)⟩

lemma disjoint (i) : Disjoint (Z ∪ d.A) (j i) :=
  disjoint_union_left.mpr ⟨g.dis i,(g.fresh i).disj.symm⟩

lemma nonempty (i) : (j i).Nonempty := by
  by_contra! h
  simpa [Badges.slots,h] using (g.unary i).slots

lemma injective : Function.Injective j := by
  intro i k e
  by_contra n
  obtain ⟨_,m⟩ := g.nonempty i
  exact disjoint_left.mp (g.pairs n) m (by rwa [←e])

lemma liftable : Liftable T.badges Z (univ.image j) d := by
  refine ⟨g.toPool.fits,g.disj,image_subset_iff.mpr fun i _ =>
    mem_powerset.mpr (g.low i).valid,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro _ m z
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    obtain ⟨_,m⟩ := g.nonempty i
    exact disjoint_left.mp ((g.fresh i).grains _ z) m m
  · exact forall_mem_image.mpr fun i _ => g.disjoint i
  · exact forall_mem_image.mpr fun i _ => (g.fresh i).grains

end Spout
end Tow

end Lagoon
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

