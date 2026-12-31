module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Warm
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Strand
import Mathlib.Algebra.Order.Pi
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.FusionEdge

/-!
# Spreading warmth from literal-width ray packets

At left width x and fixed right satellite Y, move the actual kernel from
an arbitrary X ticket with the chosen stamp onto an exact-width singleton (strand). Inject it
into a larger strand on which we had warmth. This pays a larger error,
proportionate to the volume increase.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Iris Sponge Sweep Cuisine Supply Filter Spin
open scoped Ac Topology

variable {I C : Type} [GeneralizedBooleanAlgebra C]
    {M : Machine I} {s : Station I} [Serre.Available.{0}]
    {p : Lamps M} {r : Recipe s.U p C}
    {wide : Qty → Prop} {fee : Qty → C → ℝ}
    {S : Finset ℕ} {m : I → Marker}
    {Y : Batch M.N} {y : Qty} {v : I → Qty}
    {h : Hearth s.U p} {w : h.setting.Watts} {hy : Fits s.U p Y}

/-- Horizontal movement at one width, stamp and satellite. -/
def Shuttle (s : Station I) (r : Recipe s.U p C) (S : Finset ℕ) (m : I → Marker)
    (x y : Qty) (Y : Batch M.N) : Prop :=
  ∀ {X X' u u' a},
    Swell M (s.onSlots S) x X u m a →
    Swell M (s.onSlots S) x X' u' m a →
    ∃ i, ChangesX s.U p (fusion M X Y) (fusion M X' Y) i ∧
      ∀ z, i.hom.push (r.k (x+y) _ z) = r.k (x+y) _ z

lemma warm_span
    {sat : Bulb (wick h hy)} {δ ε : ℝ} {t : Scalar h.setting.E} {Ω : C} {x x' : Qty}
    (recipe : r.Good s wide fee)
    (left : Mantle (s.onSlots S) p) (bal : ∀ i, (p i).Balanced)
    (mark : Final (s.onSlots S) m)
    (small : (s.onSlots S).F.White x)
    (gap : (s.onSlots S).F.White (x'-x))
    (wx : wide (x+y)) (wx' : wide (x'+y))
    (mix : ∀ {x X a}, Swell M (s.onSlots S) x X (fun _ => x) m a →
      Fits s.U p X ∧ Fits s.U p (X.mul Y) ∧
      ∃ m' c, Swell M s (x+y) (X.mul Y) (fun i => x + v i) m' c)
    (move : Shuttle s r S m x y Y)
    {a : ℝ} (ha : 0 ≤ a)
    (pay : ∀ {X X'},
      Swell M (s.onSlots S) x X (fun _ => x) m a →
      Swell M (s.onSlots S) x' X' (fun _ => x') m a →
      ∀ (hx : Fits s.U p X) (hx' : Fits s.U p X'),
        δ * rk (t.app (fire h hx')).range ≤ ε * rk (t.app (fire h hx)).range)
    (ray : ∀ A (E : Battery M), Strand (s.onSlots S) x' A m →
      Tendsto (fun i => s.unit m i * (M.bench i).rank (E i)) s.U.f (𝓝 a) →
      Warm w sat δ t (post A E) (r.k (x'+y) _ Ω))
    {X : Batch M.N} {u} (req : Swell M (s.onSlots S) x X u m a) :
    Warm w sat ε t X (r.k (x+y) _ Ω) := by
  obtain ⟨E,hE⟩ := spool M (s.onSlots S) m ha
  obtain ⟨A,l⟩ := strand left.stock small mark
  obtain ⟨D,n,e⟩ := l.extend left.stock gap
  rw [add_sub_cancel] at n
  have L := l.swell E hE
  have N := n.swell E hE
  obtain ⟨xl,yl,_,_,L'⟩ := mix L
  obtain ⟨xn,_,_,_,N'⟩ := mix N
  obtain ⟨f,hf⟩ := insert_post left bal E e hE xl xn
  have sub : x ≤ x' := sub_nonneg.mp gap.nonneg
  have map := recipe.sends wx L' wx' N' (add_le_add sub le_rfl)
    (Eventually.of_forall fun _ => add_le_add sub le_rfl) (f.wr Y) Ω
  have hot := (ray _ E n hE).inject
    ⟨f.map p,(f.wr Y).map p,hf,map,Eventually.of_forall (hit_wr p f Y)⟩
    xl yl (pay L N xl)
  obtain ⟨g,move,arr⟩ := move req L
  exact hot.drift move (arr _)

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
