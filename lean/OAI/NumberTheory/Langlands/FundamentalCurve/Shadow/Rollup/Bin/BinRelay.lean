module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.Bin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.Relay
import Mathlib.Order.Filter.Finite

/-!
# Pack an infinite family by return of finite bins

Use a filter along which the finite subsets eventually contain each
row. We ask that the individual wire objects return (links to
themselves), not any simultaneous choices of isomorphisms or maps on
arrows across such wires. The words then have links to themselves
by tensor construction.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.Bin
open scoped Ac Classical
open Filter

variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C]
variable {V : Type} {P : Pool V} {L : V → C} {I : Set P.I}
variable {ι : Type} {l : Filter ι} (r : Relay l C)

section

-- Tensor witnesses on returning words.
private def link (s : Shape) :
    ∀ (f : s.pos → C), (∀ t, r.Link (fun _ => f t) (f t)) →
      r.Link (fun _ => s.eval f) (s.eval f) :=
  Shape.rec (motive := fun s => ∀ (f : s.pos → C), (∀ t, r.Link (fun _ => f t) (f t)) →
      r.Link (fun _ => s.eval f) (s.eval f))
    (fun _ _ => r.unit)
    (fun _ h => h ())
    (fun _ _ x y _ h =>
      r.pair (x _ (fun i => h (.inl i))) (y _ (fun i => h (.inr i))))
    s

private def wlink
    (g : ∀ v ∈ P.wire '' I, r.Link (fun _ => L v) (L v))
    (x : P.Word) (hx : Fits I x) : r.Link (fun _ => x.objAt L) (x.objAt L) :=
  link r x.ctx.shape (fun t => L (x.ctx.lab t)) (fun t => g _ ⟨_,hx (x.slot_mem_rows t),x.label t⟩)

end

private def total {J : Set P.I} (b : Bin L J) (x : P.Word) : Raw b.Z (x.objAt L) :=
  if h : Fits J x then (b.tooth x h).raw else ⟨0,0,0⟩

variable [TensorMeasured C]

private theorem limit
    (s : ι → Set P.I) (b : ∀ i, Bin L (s i))
    (fine : ∀ j ∈ I, ∀ᶠ i in l, j ∈ s i)
    (g : ∀ v ∈ P.wire '' I, r.Link (fun _ => L v) (L v)) :
    Nonempty (Bin L I) := by
  have covers (x : P.Word) (hx : Fits I x) : ∀ᶠ i in l, Fits (s i) x := by
    simpa [Fits,Set.subset_def] using
      (eventually_all_finset x.rows).mpr (fun j hj => fine j (hx hj))
  obtain ⟨Z,⟨z⟩,len⟩ := r.carry (fun i => (b i).Z)
    (Eventually.of_forall fun i => (b i).size)
  have get (x : P.Word) (hx : Fits I x) :
      ∃ t : Tooth Z (x.objAt L), r.Sends (r.pair z (wlink r g x hx)) (r.pair z (wlink r g x hx))
        (fun i => ((b i).total x).flip) t.flip := by
    apply r.sends_tooth _ _ (fun i => (b i).total x) _ (Langlands.len C (x.objAt L))⁻¹
    · filter_upwards [covers x hx] with i hi
      rw [total, dite_eq_left hi]
      exact (b i).len_tooth x hi
    · filter_upwards [covers x hx] with i hi
      rw [total, dite_eq_left hi]
      exact ⟨((b i).tooth x hi).e.hom_inv, ((b i).tooth x hi).e.inv_hom⟩
  choose t ht using get
  refine ⟨⟨Z,len,t,?_⟩⟩
  intro x y d hx hy
  exact r.fuse _ _ _ (ht x hx) (ht y hy) (ht (x.pair y d) (hx.pair hy)) (by
    filter_upwards [covers x hx,covers y hy] with i h k
    rw [total,total,total,dite_eq_left h,dite_eq_left k,dite_eq_left (h.pair k)]
    exact (b i).fuse x y d h k)

public theorem of_relay
    (pos : ∀ v, 0 < len C (L v))
    (supply : ∀ t, 0 < t → ∃ v, len C (L v) = t)
    (s : ι → Finset P.I) (fine : ∀ j ∈ I, ∀ᶠ i in l, j ∈ s i)
    (ret : ∀ j ∈ I, Nonempty (r.Link (fun _ => L (P.wire j)) (L (P.wire j)))) :
    Nonempty (Bin L I) := by
  have h : ∀ v ∈ P.wire '' I, Nonempty (r.Link (fun _ => L v) (L v)) := by
    rintro _ ⟨j,hj,rfl⟩
    exact ret j hj
  exact limit r (fun i => ↑(s i)) (fun i => (finite pos supply (s i)).some) fine
    (fun v hv => (h v hv).some)

