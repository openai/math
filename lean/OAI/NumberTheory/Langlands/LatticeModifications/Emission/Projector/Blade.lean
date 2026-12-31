module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Spark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Double.Sword

/-!
# Blade criterion through a Lens

Interface at Lot level, at core seeds. Compare two active choices in
one horizontal edge via incoming lens from horizontal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector
open _root_.CategoryTheory PIT DG Probe ArithmeticShtukas.Double
open scoped Ac
set_option backward.isDefEq.lazyProjDelta false

variable {ι σ : Type} [Fintype σ] {L : Lab ι} {d : σ → ℕ} {s : Lab.Stencil σ ι}
    {K : Ac.{0}} [Tensor K] {I J : Type}
    {x : Lot K I} {y : Lot K J}
    {D : Type} [AddCommGroup D] {e : D → Prop}
    {A : Screen x e L} {B : Screen y e L} {m : Seal.Mode}

private theorem glint {H : Heart} {X : Roll (x.seeds e) (Line ℚ d) H.C} {r : ℝ}
    (h : A.Paints m s X r) :
    Sheen L s (A.sec m).P.price (A.key m) H (X.pre (x.take e)) r := by
  refine ⟨fun _ => h.1 _,fun hm => ?_⟩
  have q := h.2 _ _ hm
  rw [mul_one] at q
  exact q.pre _

abbrev rawShot (x : Lot K I) (e : D → Prop)
    (a : D) (c c' : x.core.V) (f : x.Arrow c.val c'.val) :
    (x.core.seeds e).edge (c,a) (c',a) :=
  .horizontal (G := x.core.graph) (H := relief e) (x := c) (y := c') f a

variable [Serre.Available.{0}] {b : x.U.Branch y.U} {P : Projector x y b}
    {c c' : x.core.V}

abbrev aimed (h : P.Admits)
    (a : D) (c c' : x.core.V)
    (f : y.Arrow (rep b.base c.val) (rep b.base c'.val)) :
    (y.core.seeds e).edge ((h.signal e).v (c,a)) ((h.signal e).v (c',a)) :=
  rawShot y e a (h.image c) (h.image c') f

/-- Conclusion given a price-coherent signal carry from the horizontal source. -/
theorem blade
    [PricingAPI] [ComparisonAPI] [PrismLaw] [MintLaw]
    [GenerationAPI] [SealLaw]
    {X : Rig x e (Line ℚ d)} {Y : Rig y e (Line ℚ d)}
    (plug : P.Plugged) (q : P.Splice X Y) (fits : X.Fits)
    {r r' rf : ℝ}
    (cover : s.Covers L)
    (src : A.Paints m s X.roll r)
    (tgt : B.Paints m s Y.roll r')
    (ready : A.scene.Ready)
    (dense : A.scene.Dense m (x.take e))
    {F : (A.sec m).C ⟶ (B.sec m).C}
    (h : P.Emits m A B rf F)
    (carry : (h.admits.signal e).Carry ((A.key m).post F.h) (B.key m))
    (clear : Flash.Clear x.U x.H)
    (k : P.Twins)
    (a : D)
    (f g : y.Arrow (rep b.base c.val) (rep b.base c'.val))
    (l : Shines k c.val c'.val f g)
    {W} (t : (A.key m).obj (c',a) ⟶ W)
    {w} (hw : w ∈ L.tube) (cut : ℝ) :
    let p := (B.sec m).P.price w
    p.readIm p.Z cut ((B.key m).map (aimed h.admits a c c' f) ≫
      (carry.iso (c',a)).inv ≫ F.h.map t) =
    p.readIm p.Z cut ((B.key m).map (aimed h.admits a c c' g) ≫
      (carry.iso (c',a)).inv ≫ F.h.map t) := by
  refine sword cover ready dense h.shows (h.admits.full e) carry
    ((glint tgt).post (K := Flash.combined b y.H) (Flash.right_scales b y.H)) (glint src)
    plug.flash.left_scales (q.yoke h.admits plug fits)
    (aimed h.admits a c c' f) (aimed h.admits a c c' g)
    (plug.flash.stack clear (k.batch plug)) ?_ t hw cut
  intro u b₁ _ b₂ _
  have shine := shines_lit k c.val c'.val f g q.u l
  have lit := ((shine.wl q.stamp).wr (q.reel u)).place plug
  exact lit.pair _ _ clear (fits ((x.take e).obj (c,a)) u b₁) (fits ((x.take e).obj (c',a)) u b₂)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector
