module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove.Burns.IndoorDust
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Level
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Load

/-!
# Comparing across the era
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln
open Filter Topology Supply Vacuum Dust
open scoped Ac

variable {I : Type} {U : UFrame I} {S : Shelf} {r : I → RateCard} {p : I → Stove}
  {d : Dial} {v : Volume} {s : ℕ} {X Y Z : Badges}

abbrev Slice (p : I → Stove) := Σ i, (p i).ι

abbrev span (p : I → Stove) (r : I → RateCard) (X : Badges) (w : Slice p) :=
  scale r X w.1

namespace Slice

variable (w : Slice p)

abbrev stove := p w.1

abbrev gear := (stove w).A w.2

abbrev chart := (stove w).h w.2

abbrev error (X) := (stove w).error X w.2

abbrev errors {ι : Type} [Fintype ι] (X : ι → Badges) := (stove w).errors X w.2

end Slice

def Tiny (U : UFrame I) (p : I → Stove) (r : I → RateCard) (X : Badges)
    (f : Slice p → ℝ) :=
  Cap (era U p) (span p r X) f 0

lemma Tiny.sum {ι : Type} [Fintype ι] {y : ι → Badges}
    (h : ∀ j, Tiny U p r X fun w => w.error (y j)) :
    Tiny U p r X fun w => w.errors y :=
  Cap.sum_zero h

lemma Tiny.load {f} (h : Tiny U p r Y f) (q : Load S X Y) (k : Rise U S r) :
    Tiny U p r X f :=
  Cap.unit h ((U.bindFst _).tendsto.eventually (q.scale_eq k))

lemma Used.unary (x : S.Unary s X) : Used S X := .inl ⟨_,x⟩

lemma Load.used (h : Load S X Y) (x : S.Unary s X) : Used S Y :=
  .unary (h.unary x)

namespace Baked

variable (b : Baked U S d r p v)
include b

lemma rise : Rise U S r := by
  intro x y hx hy e k
  rw [← (U.bindFst (fun i => (p i).V)).map_eq,tendsto_map'_iff]
  exact b.steam.speed hx hy e k

lemma tiny (x : Used S X) : Tiny U p r X (fun w => w.error X) := b.small x

lemma error (x : S.Unary s X) (q : Load S X Y) :
    Tiny U p r X (fun w => w.error Y) :=
  (b.tiny (q.used x)).load q b.rise

lemma errors (x : S.Unary s X) {ι : Type} [Fintype ι] {y : ι → Badges}
    (q : ∀ j, Load S X (y j)) :
    Tiny U p r X (fun w => w.errors y) :=
  Tiny.sum fun j => b.error x (q j)

lemma rank (x : S.Unary s X) :
    Level U (scale r X) (fun i => (p i).G.rank ((p i).g.book.v X)) (v s (width X)) :=
  Level.descend (b.steam.rank x) (b.tiny (.unary x)) scale_pos
    (b.burns.mono fun _ h => h.rank (.unary x))

lemma emit (x : S.Unary s X) (y : S.Unary s Y) (l : S.Lags Y X) (disj : Disjoint X Y) :
    Cap U (scale r X) (fun i =>
      (p i).G.counter.loss ((p i).g.mill.emit X (X ∪ Y) {Y} Y false)) 0 :=
  let q := Load.one x.sub y.sub l
  Cap.descend (b.steam.emit x y l disj) (Cap.add_zero (b.tiny (.unary x)) (b.error x q)) scale_pos
    (b.burns.mono fun _ h => h.emit (.unary x) y.sub (q.used x) disj)

lemma square {j : Fin d.size → Badges} (sq : S.Square s X j) :
    Cap U (scale r X) (fun i =>
      ((p i).g.mill.square X (Finset.univ.image j) j).null (p i).G.counter) (v s (width X)) := by
  have f : ∀ i, Load S X (Stove.nodes X j i) :=
    fun i => .one sq.ctx.sub (sq.each i).sub (sq.lags i)
  have g : ∀ i, Load S X (Stove.edges X j i) :=
    fun i => (f _).grow (sq.each i.hi).sub (sq.lags _)
  have t : Finset.univ.image j ⊆ S.inventory.powerset :=
    Finset.image_subset_iff.mpr fun i _ => Finset.mem_powerset.mpr (sq.each i).sub
  exact Cap.descend (b.steam.cube sq) (Cap.add_zero (b.errors sq.ctx f) (b.errors sq.ctx g)) scale_pos
    (b.burns.mono fun _ h => h.square sq t
      (fun i => (f i).used sq.ctx) (fun i => (g i).used sq.ctx))

end Baked
end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
