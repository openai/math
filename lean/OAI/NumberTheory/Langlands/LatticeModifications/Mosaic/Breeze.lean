module

public import OAI.NumberTheory.Langlands.AG.Wind
public import OAI.NumberTheory.Langlands.AG.Glass.Reflect
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Starlight

/-!
# An edgewise wind preserves the skies
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

namespace Mosaic
open QC Pennon GD

variable [Finite E]
  {Y : Space k} {G : GD X} {f : X ⟶ chain p k w} {a : Mosaic w}
  {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]

structure Breeze (a : Mosaic w) (G : GD X) (f : X ⟶ chain p k w) where
  w : Wind G ((QC.pull f).obj (a.sextant p k))
  heading : ∀ ⦃A⦄ {x y : X A} {b} (e : G.Edge b x y),
    w.act e ((a.heading p k).eval (f.app x)) = (a.heading p k).eval (f.app y)
  low : ∀ {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
    {x y : X (CommAlgCat.of k K)} {b} (e : G.Edge b x y) t,
    a.Hits (f.app x) → a.Low (f.app x) t → a.Low (f.app y) (w.act e t)

namespace Breeze
variable (b : a.Breeze G f)

abbrev pull {H : GD Y} {g : Y ⟶ X} (m : H.Map G g) : a.Breeze H (g ≫ f) :=
  ⟨b.w.pull m,fun _ _ _ _ e => b.heading (e.push m),fun e => b.low (e.push m)⟩

omit [ZeroCast K p] in
include b in
lemma hits_iff {x y : X (CommAlgCat.of k K)} {r} (e : G.Edge r x y) :
    a.Hits (f.app x) ↔ a.Hits (f.app y) := by
  rw [a.hits_iff_heading,a.hits_iff_heading,← b.heading e]
  exact ((b.w.eqc.actEquiv e).map_eq_zero_iff).symm

lemma steady : Glass.Temper ((a.steady p k).pull (Pennon.pull _ f)) (action b.w.eqc) := by
  intro _ _ _ _ _ r l t h
  let e : G.Edge r l.1 (G.tgt.app r) := ⟨t,rfl⟩
  constructor
  · exact ⟨⟨_,h.1⟩,b.heading e⟩
  · rintro hy _ ⟨v,rfl⟩
    have hx := (b.hits_iff e).mpr hy
    exact b.low e _ hx (h.2 hx _ v.2)

lemma clear : Glass.Temper ((a.clearSky p k).pull (Pennon.pull _ f))
    (action b.w.eqc.withOne) := by
  intro _ _ _ _ _ r l t h
  let e : G.Edge r l.1 (G.tgt.app r) := ⟨t,rfl⟩
  refine ⟨(b.hits_iff e).mp h.1,?_⟩
  rintro _ ⟨v,rfl⟩
  exact b.low e _ h.1 (h.2 _ v.2)

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Breeze
