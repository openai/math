module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canopy
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Canopy eyes on high levels

An orbit closure floor bounds every shade dimension from below;
a high-level matching upper bound forces minimality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


namespace Badge

def Leafy (b : Badge S R.home) (l : ℕ) : Prop :=
  1 ≤ l ∧ (S.gd l).Eye (S.overhead l) (b.shade l)

variable {b : Badge S R.home} {l : ℕ}

lemma Leafy.orchard (h : b.Leafy l) {I : Type} [Subsingleton I] :
    Orchard (fun _ : I => b) l :=
  ⟨fun _ _ n => (n (Subsingleton.elim ..)).elim,fun _ => h.2.irred, fun _ => h.2.dim⟩

lemma Leafy.settled [S.CanopyAPI] (h : b.Leafy l) : b.Settled l := by
  intro m hm
  have : NeZero l := ⟨Nat.ne_zero_of_lt h.1⟩
  have : NeZero m := ⟨Nat.ne_zero_of_lt (h.1.trans (ENat.natCast_le_natCast.mp hm))⟩
  exact (Shape.CanopyAPI.propagate (b := b) h.2 hm).2

variable [ChartDimAPI R.k] [S.BedAPI]

lemma Leafy.minimal (h : b.Leafy l) {x} (hx : x ∈ b.shade l) :
    ∀ y ∈ (S.gd l).hull {x}, x ∈ (S.gd l).hull {y} := by
  have : NeZero l := ⟨Nat.ne_zero_of_lt h.1⟩
  have through {z} (hz : z ∈ b.shade l) : (S.gd l).hull {z} = b.shade l :=
    (S.bed l).minimal h.2 (GD.isClosed_hull ..) (GD.stable_hull _ _)
      (GD.hull_min (Set.singleton_subset_iff.mpr hz) h.2.closed h.2.stable)
      ⟨z, GD.subset_hull _ rfl⟩
  rw [through hx]
  intro _ hy
  rwa [through hy]

open _root_.CategoryTheory in
lemma eventually_leafy [S.OrbitLaw] :
    ∀ᶠ l in atTop, ∀ b : Badge S R.home, b.Leafy l := by
  obtain ⟨n,w⟩ := Shape.OrbitLaw.eventual_all (S := S)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop n] with l hp hn b
  have : NeZero l := ⟨Nat.ne_zero_of_lt hp⟩
  obtain ⟨X,f,c,d,hf,hs,x,e⟩ := w _ hn b
  have bed := S.bed l
  refine ⟨hp,GD.isClosed_hull ..,GD.stable_hull _ _,?_,
    bed.fresh.hull_irred bed.charted isIrreducible_singleton⟩
  have sub : b.shade l ⊆ Set.range (ptMap f) := by
    apply GD.hull_min _ hf.pt.isClosed_range hs
    rintro _ rfl
    refine ⟨Axle.spot x, ?_⟩
    rw [Axle.spot,← bpt_comp,Category.assoc,ofPoint_comp,e]
    rfl
  exact ((Cup.Slim.range c bed.charted d f).subset sub).dim_red bed.charted (GD.isClosed_hull ..)

end Badge

namespace Watermark

def Bare (S : Shape R) : Prop :=
  ∀ᶠ l : ℕ in atTop,
    ∀ x, (∀ y ∈ (S.gd l).hull {x}, x ∈ (S.gd l).hull {y}) →
    ∀ r : EPicR (S.gd l), r ∈ (S.gd l).weakAt x

def Breathing (S : Shape R) : Prop :=
  ∀ᶠ l in atTop, ∀ {A : Ordnance S}, A.Armed → ∀ X : A.Rig, X.O.level = l →
    ∀ d, X.M.Yielding d → ∃ r > 0, X.Apertured d r

lemma tall [ChartDimAPI R.k] [S.BedAPI] [S.OrbitLaw] [S.CanopyAPI]
    (bare : Bare S) (breath : Breathing S) : Tall S := by
  filter_upwards [bare,breath,Badge.eventually_leafy (S := S)] with l u small v
  refine ⟨fun b => (v b).settled,?_, small⟩
  rintro A X rfl b i hi
  have hb := v b
  have lo : (1 : ℕ∞) ≤ X.O.level := by exact_mod_cast hb.1
  let g := X.farm.special.baseMap
  have h (z) : 0 ≤ i.eval (EPicR.pull g z) :=
    GD.weakAt_pull g i.pt (u _ (hb.minimal hi) z) i rfl
  have zero (z) : i.eval (EPicR.pull g z) = 0 :=
    le_antisymm (by simpa using h (-z)) (h z)
  rw [X.farm.hrz_eq lo,Special.pull_low]
  exact zero _
end Watermark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
