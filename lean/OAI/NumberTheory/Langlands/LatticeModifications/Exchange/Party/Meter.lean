module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Mirror
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Outgoing

/-!
# Fee meters

Euler outputs of batches. The finite sums over cohomological
degrees are genuine (finite support). Fee arrows at a layer become
one arrow.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party

open Pair Rink
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M ι : Type} {x : Hall S} {y : Hall S} (g : Game x y M ι)

private theorem window {b : Booth x} (h : b.Good) (l : b.Label) (Z : x.cat) :
    ∃ s : Finset ℤ, ∀ j ∉ s, IsZeroA (obs (x.view (b.idx l)) Z j) := by
  have f := h.projects.forward l
  obtain ⟨a,c,ha,hc⟩ := b.price.bounded Z
  let d : ℝ := b.shape.depth + 1/100
  have A : Above (x.view (b.idx l)) (a-d) Z :=
    f.above (fun _ lt => b.price.high_mono ha lt.le)
  have C : Below (x.view (b.idx l)) (c+d) Z := f.below hc
  refine ⟨Finset.Icc ⌈-(c+d)⌉ ⌊-(a-d)⌋, fun j hj => ?_⟩
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, not_and_or, not_le, not_le] at hj
  exact hj.elim (fun h => C j (by linarith only [h])) (fun h => A j (by linarith only [h]))

theorem window_span (cover : x.Covers) (i : x.ix) (Z : x.cat) :
    ∃ s : Finset ℤ, ∀ j ∉ s, IsZeroA (obs (x.view i) Z j) := by
  obtain ⟨_,p⟩ := cover {i}
  obtain ⟨s⟩ := p i (Finset.mem_singleton_self i)
  choose t ht using fun k => window (s.good k) (s.label k) Z
  refine ⟨Finset.univ.biUnion t, fun j hj => ?_⟩
  refine (s.total (x.cat.pack (x.cat.shift Z j))).symm.trans
    (Finset.sum_eq_zero fun k hk => ?_)
  have z := ht k j (fun e => hj (Finset.mem_biUnion.mpr ⟨k,hk,e⟩))
  unfold obs at z
  rw [z.eq_from ((s.incl k).app (x.cat.pack (x.cat.shift Z j))), Mor.seq_zero]

private abbrev term (i : x.ix) (Z : x.cat) (j : ℤ) :=
  (-1 : ℝ) ^ j * len x.coeff (obs (x.view i) Z j)

private theorem support (cover : x.Covers) (i : x.ix) (Z : x.cat) :
    (Function.support (term i Z)).Finite := by
  obtain ⟨s,hs⟩ := window_span cover i Z
  refine s.finite_toSet.subset ?_
  intro j hj
  by_contra h
  exact hj (by rw [term,(len _).isZero (hs j h), mul_zero])

variable {I : Type} [Finite I]

theorem euler_pack (cover : x.batch.Covers) (a : I → x.ix) (Z : x.cat) :
    (x.batch.atom (pack a)).euler Z = ∑ᶠ i, (x.atom (a i)).euler Z := by
  let := Fintype.ofFinite I
  change (∑ᶠ j, term (pack a) Z j) = ∑ᶠ i, ∑ᶠ j, term (a i) Z j
  rw [finsum_eq_sum_of_fintype (α := I)]
  apply Eq.trans _ (finsum_sum_comm _ (fun j i => term (a i) Z j)
    (fun i _ => support cover (one (a i)) Z))
  refine finsum_congr fun j => ?_
  simp only [term, ← Finset.mul_sum]
  have h := biproLen (biproData (fun i => obs (x.view (a i)) Z j))
  rw [finsum_eq_sum_of_fintype] at h
  exact congrArg ((-1)^j * ·) h

private theorem meter (cover : x.batch.Covers) (a : I → x.ix) (Z : x.cat) (c : ℂ)
    (h : ∀ i, (x.atom (a i)).euler Z = c) :
    (x.batch.atom (pack a)).euler Z = ((Nat.card I : ℝ) : ℂ) * c := by
  let := Fintype.ofFinite I
  rw [euler_pack cover, finsum_eq_sum_of_fintype]
  simp [Complex.ofReal_sum,h,Nat.card_eq_fintype_card]

variable {τ : Type} [Finite τ] {dim : τ → ℕ} {p : Panel dim}
  (pos : ι → ℂ) (m : Mosaic y p) (b : Budget) (P : Price y.cat)

abbrev simple {i k : x.ix} (f : Mor (x.wire i) (x.wire k)) :
    Step ι (one i) (one k) :=
  ⟨pos, 1, f⟩

abbrev earned (a c : I → x.ix) (f : ∀ i, Mor (x.wire (a i)) (x.wire (c i))) :
    Step ι (pack a) (pack c) :=
  ⟨pos, Nat.card I, rides a c f⟩

theorem pays_simple {i k : x.ix} (f : Mor (x.wire i) (x.wire k))
    (h : Paid g pos m f) :
    Pays g.batch (m.booth b P) (simple pos f) where
  paid Z := (h.paid Z).trans (by simp only [Complex.ofReal_one, one_mul])
  earlier Z := (h.earlier Z).trans (by simp only [Complex.ofReal_one, one_mul]; rfl)
  kernel l ω := runsY g (tiles m b l) (i := one i) (k := one k) f ω (fun _ => h.kernel _ ω)

theorem pays_earned (cover : x.batch.Covers)
    (a c : I → x.ix) (f : ∀ i, Mor (x.wire (a i)) (x.wire (c i)))
    (h : ∀ i, Paid g pos m (f i)) :
    Pays g.batch (m.booth b P) (earned pos a c f) where
  paid Z := meter cover _ _ _ (fun i => (h i).paid Z)
  earlier Z := meter cover _ _ _ (fun i => (h i).earlier Z)
  kernel l ω := runsY g (tiles m b l) (rides a c f) ω
    (fun _ => runsX g a c f _ ω (fun i => (h i).kernel _ ω))

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party
