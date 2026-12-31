module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Next
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.PerfectionScheme
public import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Absolute Demazure family
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n d : ℕ} {X Y : Space k} {A : CommAlgCat.{0} k} [PerfectRing A p]

section
variable (p k n d)

abbrev wire (X : Space k) := GhostSystem.trivial p (GD.discrete X) n

structure Dial where
  base : Space k
  pqp : PerfectQP base
  uc : UniversallyClosed base.toPt
  flag : Stave (wire p k n base) d
  starts : flag.Starts
  inj {A : CommAlgCat.{0} k} [PerfectRing A p] :
    Function.Injective (flag.atPt : base A → _)
  onto {A : CommAlgCat.{0} k} [PerfectRing A p] (w : Strip p n d A) :
    w.v 0 = Lat.std .. → ∃ x : base A, flag.atPt x = w

end

namespace Ribbon

variable {α : Type*} {R : α → α → Prop}

def snoc (w : Ribbon R d) (a) (ha : R (w.v (Fin.last d)) a) : Ribbon R (d+1) where
  v := Fin.snoc w.v a
  step i := by
    cases i using Fin.lastCases with
    | last => simpa using ha
    | cast i => simpa only [Fin.succ_castSucc,Fin.snoc_castSucc] using w.step i

@[simp] lemma snoc_cast (w : Ribbon R d) (a ha) (i) :
    (w.snoc a ha).v i.castSucc = w.v i :=
  by simp [snoc]

@[simp] lemma snoc_last (w : Ribbon R d) (a ha) :
    (w.snoc a ha).v (Fin.last _) = a :=
  by simp [snoc]

def init (w : Ribbon R (d+1)) : Ribbon R d where
  v i := w.v i.castSucc
  step i := w.step i.castSucc

end Ribbon
namespace Dial

variable [ChartedAPI k]

instance (D : Dial p k n d) : QcSepScheme D.base := D.pqp.qcSepScheme
instance (D : Dial p k n d) : IsPerfect p D.base := by
  have := ZeroCast.charP k p
  exact D.pqp.charted.isPerfect p

variable (p k n)

private lemma zero : Nonempty (Dial p k n 0) := by
  have := ZeroCast.charP k p
  let w := Ribbon.refl (Lat.Down 1) (Lat.std p n k)
  let s := w.const (GD.discrete (pt k))
  have hs : s.Starts := Ribbon.const_starts _ _ rfl
  refine ⟨⟨pt k, .pt p, (PQPProper.of_isIso (𝟙 _)).universallyClosed, s, hs,
    fun _ => rfl, ?_⟩⟩
  intro A _ v hv
  refine ⟨(),Ribbon.ext_v fun i => ?_⟩
  obtain rfl : i = 0 := by omega
  exact (hs ()).trans hv.symm

variable [AmpleAPI] [Grass.API]

private lemma succ (D : Dial p k n d) : Nonempty (Dial p k n (d+1)) := by
  have := ZeroCast.charP k p
  let L := D.flag.v (Fin.last d)
  let Y := Next.space L
  let Z := Y.perfection p
  let g := perfection.proj p Y
  let f := g ≫ Grass.π _ _
  have hpqp : PQPProper f := by
    dsimp only [f,g]
    rw [← Hom.perfection_proj]
    exact ((Grass.projMap (fun _ x => (L.hasRank_red.isBundle x).finite) 1).pqpProper p).comp
      (.of_isIso _)
  let M : (wire p k n Z).Lat := {
    atPt x := Next.nextLat L (g.app x)
    map φ x := by rw [Next.map_next, g.naturality]
    act _ := Lat.gauge_one _
  }
  let w : Stave (wire p k n Z) d := D.flag.pull (GD.fromDiscrete _ f)
  have step : (w.v (Fin.last d)).Down 1 M := fun _ _ x => Next.down L (g.app x)
  let v := w.snoc M step
  have cast {A : CommAlgCat.{0} k} [PerfectRing A p] (x : Z A) (i) :
      (v.atPt x).v i.castSucc = (D.flag.atPt (f.app x)).v i := by
    rw [Ribbon.atPt_v,Ribbon.snoc_cast]
    rfl
  have last {A : CommAlgCat.{0} k} [PerfectRing A p] (x : Z A) :
      (v.atPt x).v (Fin.last _) = Next.nextLat L (g.app x) := by
    rw [Ribbon.atPt_v,Ribbon.snoc_last]
  have pg : PerfectEquiv p g := .proj p Y
  refine ⟨⟨Z, hpqp.rep.domain D.pqp, hpqp.universallyClosed.comp D.uc,
    v, fun _ _ x => (cast x 0).trans (D.starts _), ?_, ?_⟩⟩
  · intro A _ x y h
    refine (pg A).1 (Next.ext _ _ _ (show f.app x = f.app y from ?_) ?_)
    · refine D.inj (Ribbon.ext_v fun i => ?_)
      rw [← cast,h,cast]
    · rw [← last,h,last]
  · intro A _ w hw
    obtain ⟨x,e⟩ := D.onto w.init hw
    have h : Lat.Down 1 (L.atPt x) (w.v (Fin.last _)) := by
      change Lat.Down 1 ((D.flag.atPt x).v _) _
      rw [e]
      exact w.step (Fin.last d)
    obtain ⟨y,hx,hy⟩ := Next.realize L x h
    obtain ⟨z,rfl⟩ := (pg A).2 y
    refine ⟨z,Ribbon.ext_v fun i => ?_⟩
    cases i using Fin.lastCases with
    | last => exact (last z).trans hy
    | cast i =>
      rw [cast,show f.app z = x from hx,e]
      rfl

theorem exists_dial (d : ℕ) : Nonempty (Dial p k n d) := by
  induction d with
  | zero => exact zero p k n
  | succ d ih => exact ih.elim (succ p k n)

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
