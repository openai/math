module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Market

/-!
# Infinitesimal rotations: lens interface

Each active representation comes with a way of reading off a priced
representation matrix by integrating market scores at pairs of states.
The market law thus implies orthogonality (U12.2 Eq27 and U12.3
centering before Eq29).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor

open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius
attribute [local irreducible] Kernel.score

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {K : Kernel D G} {E : Experiments D} {n : ℕ}
variable {S : UDual G → Prop} {d : UDual G → ℝ} {X : UDual G}

def bid (d : UDual G → ℝ) (X : UDual G) (x y : Slot G) : X.Mat :=
  star (A X (1+d X) x + 1) * (A X (-d X) y + 1)

variable (K) in
def quoteAt (f : D → ℝ) (x y : Slot G) (w : G × G) :=
  K.score (price x) (price y) f (x.2*w.1) (y.2*w.2)

variable [IsTopologicalGroup G] [CompactSpace G]

variable (K d X) in
structure Lens where
  f : D → ℝ
  test : NTest (allowed 1 1) f
  far : ∀ a ∈ tsupport f, 8 ≤ scale a
  cont : Continuous (fun z : (Slot G × Slot G) × G × G => quoteAt K f z.1.1 z.1.2 z.2)
  weight : G × G → X.Mat
  continuous : Continuous weight
  read (x y) :
    (haarPair G).cen (fun w => quoteAt K f x y w • weight w) = bid d X x y

variable (K S d) in
def Lenses : Prop :=
  ∀ X, S X → Nonempty (Lens K d X)

variable (L : Lens K d X)

lemma Lens.cont_q {T : Type} [TopologicalSpace T] {x y : T → Slot G} {w : T → G × G}
    (cx : Continuous x) (cy : Continuous y) (cw : Continuous w) :
    Continuous (fun i => quoteAt K L.f (x i) (y i) (w i)) :=
  L.cont.comp ((cx.prodMk cy).prodMk cw)

def Lens.tag (L : Lens K d X) (i j : Fin n) (w : G × G) : Tag D G n where
  i := (i,w.1,0)
  j := (j,w.2,1)
  ne := by simp
  f := L.f
  test := L.test
  far _ := L.far

lemma Lens.center (i j : Fin n) (w) :
    (tape K 1 seat).2 (L.tag i j w) = quoteAt K L.f unit unit w := by
  change K.score 1 1 L.f w.1 w.2 = K.score 1 1 L.f (1*w.1) (1*w.2)
  simp

variable [T2Space G]
variable {r : ∀ i : Fin n, Rule K i} {ref : Fin n} {m : Mean (Gauges G n)}
include L

lemma Market.bid_eq (h : Market r ref m) (i j : Fin n) :
    m.cen (fun g => bid d X (g i) (g j)) = 1 := by
  let F (g : Gauges G n) w := quoteAt K L.f (g i) (g j) w • L.weight w
  have c : Continuous (Function.uncurry F) :=
    (L.cont_q ((continuous_apply i).comp continuous_fst)
      ((continuous_apply j).comp continuous_fst) continuous_snd).smul
      (L.continuous.comp continuous_snd)
  have e w : m.expect (fun g => quoteAt K L.f (g i) (g j) w) = quoteAt K L.f unit unit w :=
    (h.readings (L.tag i j w)).trans (L.center ..)
  have z := m.cen_swap (haarPair G) c
  unfold F at z
  simp only [Mean.cen_smul_const,e,L.read] at z
  exact z.trans (by simp [bid])

lemma Market.ortho (h : Market r ref m) (hr : ∀ g ∈ m.support, g ref = unit) (i j : Fin n) :
    m.cen (fun g => cross d X (g i) (g j)) = 0 := by
  let F i j (g : Gauges G n) := bid d X (g i) (g j)
  have c i j : Continuous (F i j) :=
    (((A_cont ..).comp (continuous_apply i)).add continuous_const).star.mul
      (((A_cont ..).comp (continuous_apply j)).add continuous_const)
  calc
    _ = m.cen (fun g => F i j g - F i ref g - F ref j g + 1) := by
      apply m.cen_congr_support (by fun_prop)
        (((c _ _).sub (c ..) |>.sub (c ..)).add continuous_const)
      intro g hg
      simp only [Pi.add_apply,Pi.sub_apply,cross,F,hr g hg,bid,star_add,star_one,A_unit,
        star_zero,zero_add,add_mul,mul_add,one_mul,mul_one,zero_mul,mul_zero]
      abel
    _ = 0 := by
      rw [Mean.cen_add,Mean.cen_sub,Mean.cen_sub,Mean.cen_const]
      unfold F
      simp [h.bid_eq L]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor
