module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Bound
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Disk.Compress
import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Full.Cut
import OAI.NumberTheory.Langlands.FundamentalCurve.Pool
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.WireProof

/-! Transfer carrier height back to detector pool.

When taking infimum of carrier cost in a pool algebra on a finite word we'd be
home already; for a general pool algebra, **compress**. By combining with a wire,
ensure the pool algebra already has an anchor wire in it (all definite Hilbert points
for height vectors can be approached on this wire). Compute cost testing on square
lifts from just that wire. Improving one such lift uses just a single unit. Enlarging
the word to swallow that unit, the algebra there is a candidate charging at least
the carrier height. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Rail

open Analysis.Langlands

open FundamentalCurve Forms _root_.CategoryTheory Scope Shadow Pairing
open scoped Ac
attribute [local instance low] InnerProductSpace.complexToReal
variable {C : Ac.{0}} [Tensor C] {S : Scope C} {n : ℕ}
  {k : Type} [Field k] [Points k] [Points.HeightAPI k]
variable {T : Scope C} {U : Studio T k} {V : U.Venue S n} {v : V.Valid}
  {a : v.hall.Action} {m : Metering U.K}
  (r : Rail (v.colors a) m)
  (p : r.plane.Valid) (s : System r.plane.disks)
  {R R' : CommAlgCat.{0} k} {ρ : R →ₐ[k] a.axes.d.R}

include p s

omit [Points.HeightAPI k] in
private theorem small :
    ∃ (R : CommAlgCat.{0} k) (ρ : R →ₐ[k] a.axes.d.R) (J : Finset a.axes.P.I),
      Trop.ManyUnits k R ∧ a.axes.meter.Rational ρ ∧ (r.disk ρ).Anchored ∧
      ∀ x, ρ x ∈ a.axes.d.onWord J := by
  obtain ⟨⟨X, b⟩, ab⟩ := s.anchor
  change (r.plane.disk b).Anchored at ab
  obtain ⟨i, hi⟩ := r.plane.D.pool.wire_onto ⟨X, b.pos⟩
  let w := r.plane.D.pool.single _ _ hi
  obtain ⟨hs, e⟩ := r.here p w b
  rw [e] at ab
  have := v.family.all.laws
  exact ⟨_, _, w.rows, b.many p.priced, hs, ab, fun _ => v.family.all.good.toSound.place_mem w _⟩

omit [Points.HeightAPI k] in
theorem has_actor : Nonempty a.axes.Actor := by
  obtain ⟨_, _, _, many, hr, _⟩ := r.small p s
  obtain ⟨b, _⟩ := r.actor many hr
  exact ⟨b⟩

private theorem compress (many : Trop.ManyUnits k R) (hr : a.axes.meter.Rational ρ)
    (ar : (r.disk ρ).Anchored) {J} (hJ : ∀ x, ρ x ∈ a.axes.d.onWord J)
    {τ : R' →ₐ[k] a.axes.d.R} (ht : a.axes.meter.Rational τ) (full : Full τ)
    (f : R ⟶ R') (l : a.axes.P.Move) (hf : ∀ x, τ (f x) = a.axes.d.move l (ρ x)) (t) :
    r.plane.height t ≤ (r.disk τ).cost t := by
  have := v.family.all.laws
  have := r.law.regular
  refine (r.moves many hr ht f l hf).compress (r.good many hr)
    (r.good (full.many ht) ht) ar t ?_
  intro u
  obtain ⟨I, hI⟩ := a.axes.d.cover (τ u)
  obtain ⟨K, hK⟩ := a.axes.d.cover (τ ↑u⁻¹)
  classical
  obtain ⟨w, Iw, Kw, Jw⟩ :
      ∃ w : r.plane.D.pool.Word, I ⊆ w.rows ∧ K ⊆ w.rows ∧ J.map l.emb ⊆ w.rows := by
    obtain ⟨w, e⟩ := r.plane.D.pool.exists_word (I ∪ K ∪ J.map l.emb)
    exact ⟨w, by rw [e]; exact ⟨Finset.subset_union_left.trans Finset.subset_union_left,
      Finset.subset_union_right.trans Finset.subset_union_left, Finset.subset_union_right⟩⟩
  have snd := v.family.all.good.toSound
  obtain ⟨S, i, j, z, β, hij, hz, hb, e⟩ := full.cut (a.axes.d.onWord w.rows)
    (r.put w) (snd.place_mem w) (fun _ => snd.lift_word w _) f
    (fun x => by rw [hf]; exact a.axes.d.mono Jw (a.axes.d.move_mem l (hJ x))) u
    (a.axes.d.mono Iw hI) (a.axes.d.mono Kw hK)
  let b : Cell r.plane.W w.obj :=
    ⟨Wires.word_pos w, S, β, hb, fun x => (r.emb w).rat.mp (by rw [e]; exact ht _)⟩
  obtain ⟨hs, ed⟩ := r.here p w b
  have ms := b.many p.priced
  refine ⟨_, i, j, z, hij, hz, r.good ms hs, r.moves many hr hs i l ?_,
    r.moves ms hs ht j 1 (fun x => by rw [a.axes.d.move_one]; exact (e x).symm), ?_⟩
  · intro x
    subst f
    exact (e (i x)).trans (hf x)
  rw [← ed]
  exact fun h => (s.glb t).1 ⟨⟨_, b⟩, h, rfl⟩

/-- Any anchored pool carrier (even infinite support) pays. -/
theorem pool (many : Trop.ManyUnits k R) (hr : a.axes.meter.Rational ρ)
    (ar : (r.disk ρ).Anchored) (t) :
    r.plane.height t ≤ (r.disk ρ).cost t := by
  obtain ⟨_, _, _, ms, hs, anch, hJ⟩ := r.small p s
  obtain ⟨_, _, f, g, l, u, ht, full, hf, hg⟩ := r.merge hs hr
  have := r.law.regular
  exact (r.compress p s ms hs anch hJ ht full f l hf t).trans
    ((r.moves many hr ht g u hg).cost (r.good many hr) (r.good (full.many ht) ht) ar t)

theorem actor_bound (im : m.Imprints) (b : a.axes.Actor) (q : a.axes.Anchor m b.act)
    {x d} (hd : Phi.SquareLift x d) (t) :
    r.plane.height t ≤ b.price |d| +
      ‖PSquare.map q.j.toContinuousLinearMap t - intoSquare b.price.q x‖ := by
  have eq := r.is_anchor im b q
  have g := r.good b.good b.rat
  have ab : (r.disk b.act).Anchored := by
    intro u
    refine ⟨_, g.def_of_norm ?_⟩
    rw [eq]
    exact q.j.norm_map u
  rw [← eq]
  exact (r.pool p s b.good b.rat ab t).trans (g.cost_bound hd t)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Rail
