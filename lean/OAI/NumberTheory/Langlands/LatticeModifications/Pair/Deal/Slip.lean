module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubFocus
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Register
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.RegisterOps
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Obs
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.ProgramBasic

/-!
# Playback on slips

The chosen lift and price used to listen to Y-programs are independent
of which atom of X we're interested in. Prove details of such playback,
passage through a split presentation, and comparison on an overlap.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

open Filter Topology
variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall S} {y : Hall S} {M : Type} [GeneralizedBooleanAlgebra M]
  {bank : Bank S} {d : Deal x y M} {b : Booth y} {Ω : M}

namespace Deal

structure Slip (d : Deal x y M) (b : Booth y) (Ω : M) where
  price : Price x.cat
  u : d.OfferAt b.box
  offered : d.Offered Ω u

namespace Slip

variable (l : Slip d b Ω)

section

variable (v : Voice b.station) (p : Finpartition Ω)

def note : x.cat :=
  low l.price ((l.u.enter p).play v.run.p v.sound.battery)

def finalArrow : Mor l.u.tgt (x.cat.pack (l.note v p)) :=
  (exists_isLow _ _).choose

def arrow : Mor (x.w (v.run.p.wire ⊗ₒ reg S p.parts)) (x.cat.pack (l.note v p)) :=
  ((l.u.enter p).widen v.run.p v.sound.battery).arrow ≫ₐ l.finalArrow v p

end

def Reads (v : Voice b.station) (π : ℕ → Finpartition Ω) (i : x.ix) : Prop :=
  Details (x.view i) (fun n => l.arrow v (π n))
    (fun n => (x.atom i).focus (v.run.p.second (d.mask i b.box (π n))))

variable {g : Booth x} (hd : d.Good bank) [TensorMeasured S]

include hd

/-- Playback details in a booth. -/
theorem booth [QuantAPI] (hg : g.Good) (hb : b.Good) (price : l.price = g.price)
    {v : Voice b.station} {π : ℕ → Finpartition Ω}
    (fine : d.Fine g b π)
    (track : ∀ n, (d.pad g b (π n)).swap.Tracks v.run (d.error g b (π n))) (k : g.Label) :
    l.Reads v π (g.idx k) := by
  rcases l with ⟨P, u, hu⟩
  change P = _ at price
  subst P
  let l : Slip d b Ω := ⟨g.price, u, hu⟩
  obtain ⟨m, _, hw⟩ := QuantAPI.bound g.shape b.shape
  refine ⟨fun n => m * d.error g b (π n), g.shape.depth + 3,
    by simpa using fine.2.const_mul m, fun n => ?_⟩
  have out := (hw hg hb).output _ _ v.sound (hd.pad_ok hg hb (π n)).toDuplex
    (track n) (hu.pad_partial hg hb hd (π n))
  let f := l.arrow v (π n)
  have masks := out.masks (l.finalArrow v (π n)) (exists_isLow _ _).choose_spec
  let i := x.atom (g.idx k)
  have eq : (i.run _).hom ≫ₐ i.view.map f = i.output f ≫ₐ (IsoA.refl _).hom :=
    (Mor.seq_aid _).symm
  obtain ⟨mask, epi⟩ := Detail.conjugate _ _ eq (masks.mask k) (masks.epi k)
  exact ⟨mask, epi, out.pos k, hg.projects.support_on_range out.range k⟩

variable {v : Voice b.station} {π : ℕ → Finpartition Ω}

/-- Passage to split summands. -/
theorem span {P : Price x.cat} {i} (s : Spans P i)
    (h : ∀ j, l.Reads v π ((s.booth j).idx (s.label j))) :
    l.Reads v π i := by
  let U (n) := occupied (h := x.toHouse) (l.u.enter (π n)) v.run.p v.sound.battery
  have e k : l.Reads v π k =
      Details (x.view k) (fun n => l.arrow v (π n)) (fun n => U n (x.view k)) :=
    congrArg _ (funext fun n => (occupied_eq _ _ _ hd.left.scale.exact (hd.left.atom k)
      (l.offered.kernel hd _ _)).symm)
  simp only [e] at h ⊢
  exact Details.split s.proj s.incl s.total (U := U) (fun _ => occupied_natural ..) h

omit hd
variable {h : Landing S} {p : Port x h}

omit [TensorMeasured S] in
theorem rendered (hp : p.Good) (i)
    (r : l.Reads v π (p.idx i)) :
    Details (h.screen.view i) (fun n => p.sendArrow (l.arrow v (π n)))
      (fun n => p.render i (v.run.p.second (d.mask (p.idx i) b.box (π n)))) := by
  obtain ⟨_, _, hr, hr'⟩ := r
  exact ⟨_, _, hr, fun n => Port.detail i hp (hr' n)⟩

omit [TensorMeasured S] in
private theorem rendered_pos (hp : p.Good) (hx : x.Good) (i) (a : S) (j : ℤ) (hj : j ≠ 0) :
    IsZeroA (obs (h.screen.view i) (h.cat.unpack (h.w a)) j) := by
  let T := x.w a
  apply len_faithful
  calc
    _ = len h.coeff (obs (h.screen.view i) (h.cat.unpack (p.send T)) j) :=
      (len _).iso (obsIso _ (p.seed.app a).symm.untri _)
    _ = 0 := by
      rw [Port.obs_len i hp]
      apply (len _).isZero
      have pos := (hx.atom (p.idx i)).pos a
      rcases lt_or_gt_of_ne (show (j : ℝ) ≠ 0 by exact_mod_cast hj) with hj' | hj'
      · exact pos.2 _ (neg_pos.mpr hj')
      · exact pos.1 _ (neg_neg_of_pos hj')

theorem compare [QuantAPI]
    {z : Hall S} {d' : Deal z y M} (l' : Slip d' b Ω)
    {q : Port z h} {e : Booth z}
    (hx : x.Good) (hz : z.Good)
    (ov : Overlap d d' e p q) {χ : h.cat → ℝ} (hc : h.Bounded χ)
    (r : ∀ i, l.Reads v π (p.idx i)) (w : ∀ i, l'.Reads v π (q.idx i)) :
    Tendsto (fun n => χ (p.obj (l.note v (π n))) - χ (q.obj (l'.note v (π n)))) atTop (𝓝 0) := by
  have rp i := rendered l ov.left i (r i)
  simp only [ov.render hx hz _ _ _ _ v.sound.battery] at rp
  exact Details.error rp (fun i => rendered l' ov.right i (w i))
    (fun i _ => rendered_pos ov.left hx i _) ov.projects hc.1 hc.2

end Slip
end Deal

end OAI.NumberTheory.Langlands.LatticeModifications.Pair

/-!
## Hearing an atom

Reading a Y-charge on an assembly lift by Euler lengths of X playback
against programs for that charge. Single-voice version.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

open Filter Topology
variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall S} {y : Hall S} {M : Type} [GeneralizedBooleanAlgebra M]
  {bank : Bank S} {d : Deal x y M} {b : Booth y} {Ω : M}

namespace Deal

section rows

/-- Row error, needed at individual atoms outside the fixed booths. -/
def buzz (d : Deal x y M) (b : Booth y) (i : x.ix) (p : Finpartition Ω) : ℝ :=
  ∑ᶠ j : b.Label, d.swap.deficit (b.idx j) i p

variable (hd : d.Good bank) (hb : b.Good)
include hd hb

theorem tendsto_buzz (i) : Tendsto (d.buzz b i) (atBot (α := Finpartition Ω)) (𝓝 0) := by
  have := hb.projects.ok.finite
  let := Fintype.ofFinite b.Label
  have H (j : b.Label) (_ : j ∈ Finset.univ) :=
    hd.swap.tendsto_deficit (Ω := Ω) (b.idx j) i
  unfold buzz
  simpa only [finsum_eq_sum_of_fintype, Finset.sum_const_zero] using tendsto_finsetSum _ H

omit hb in
theorem buzz_nonneg (i) (p : Finpartition Ω) : 0 ≤ d.buzz b i p :=
  finsum_nonneg fun _ => hd.swap.deficit_nonneg ..

private theorem buzz_partial {i} {a : d.swap.OfferAt i} (ha : d.swap.Offered Ω a)
    (p : Finpartition Ω) :
    b.station.Partial (fun j => d.swap.mask (b.idx j) i p) (a.enter p) (d.buzz b i p) where
  pos _ := ha.pos _
  mask j := by
    change (len y.coeff).sbDist (y.real.sub (d.swap.mask _ _ _))
      ((y.atom _).output (a.enter p).arrow).ker ≤ _
    rw [ha.kernel hd.swap]
    simpa [Length.sbDist] using buzz_nonneg (b := b) hd i p
  epi j := (ha.coker hd.swap p (b.idx j)).le.trans (by
    have := hb.projects.ok.finite
    let := Fintype.ofFinite b.Label
    rw [buzz, finsum_eq_sum_of_fintype]
    exact Finset.single_le_sum (f := fun j => d.swap.deficit (b.idx j) i p)
      (fun _ _ => hd.swap.deficit_nonneg ..) (Finset.mem_univ _))

end rows

private theorem euler_tendsto {h : House S} (i : Atom h) {A : ℕ → h.cat.ac} {B : ℕ → h.cat}
    {f : ∀ n, Mor (A n) (h.cat.pack (B n))} {U : ∀ n, Sb (i.view (A n))}
    (d : Details i.view f U) {z : ℝ}
    (ht : Tendsto (fun n => len h.coeff (U n).quot) atTop (𝓝 z)) :
    Tendsto (fun n => i.euler (B n)) atTop (𝓝 z) := by
  obtain ⟨r, w, hr, d⟩ := d
  let fob (j : ℤ) (n) := (-1 : ℝ) ^ j * len h.coeff (obs i.view (B n) j)
  have lim (j : ℤ) : Tendsto (fob j) atTop (𝓝 (if j = 0 then z else 0)) := by
    by_cases hj : j = 0
    · subst j
      have t : Tendsto
          (fun n => len h.coeff (i.view (h.cat.pack (B n))) - len h.coeff (U n).quot)
          atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => Detail.approx (d n).epi (d n).mask)
          (by simpa using hr.const_mul 2)
      unfold fob
      simpa using t.add ht
    · have t : Tendsto (fun n => len h.coeff (obs i.view (B n) j)) atTop (𝓝 0) :=
        squeeze_zero (fun _ => (len _).nonneg _) (fun n => (d n).pos _ hj) hr
      simpa [hj] using t.const_mul ((-1 : ℝ) ^ j)
  let s := Finset.Icc (-(w : ℤ)) w
  have eq (n) : i.euler (B n) = ∑ j ∈ s, fob j n := by
    apply finsum_eq_sum_of_support_subset
    intro j hne
    by_contra hx
    have : (w : ℤ) < |j| := lt_of_not_ge fun hy => hx (Finset.mem_Icc.mpr (abs_le.mp hy))
    have zero : len h.coeff (obs i.view (B n) j) = 0 := (len _).isZero ((d n).support j this)
    exact hne (by simp [zero])
  have hs : 0 ∈ s := Finset.mem_Icc.mpr (by omega)
  simp only [eq]
  simpa [hs] using tendsto_finsetSum s (fun j _ => lim j)

/-- If a slip yields details at an atom, its Euler readings approximate
the voice charge at the assembly in the opposite direction. -/
theorem Slip.ear [TensorMeasured S] [QuantAPI]
    (hd : d.Good bank) (hb : b.Good)
    {l : Slip d b Ω} {v : Voice b.station} {π : ℕ → Finpartition Ω} {i}
    (read : l.Reads v π i)
    (fine : Tendsto (fun n => d.buzz b i (π n)) atTop (𝓝 0))
    (track : ∀ n, v.run.score (d.swap.mask b.box i (π n)) ≤ 2 * d.buzz b i (π n))
    {a : d.swap.OfferAt i} (ha : d.swap.Offered Ω a) :
    Tendsto (fun n => (x.atom i).euler (l.note v (π n))) atTop
      (𝓝 (v.charge (y.cat.unpack a.tgt))) := by
  obtain ⟨m, _, hw⟩ := QuantAPI.bound b.shape b.shape
  apply euler_tendsto _ read
  let V (n) := v.run.p.second (d.mask i b.box (π n))
  have eq n :
      len x.coeff ((x.atom i).focus (V n)).quot =
      len S (v.run.p.after (d.swap.mask b.box i (π n))).quot := by
    rw [Atom.focus, usher, Detail.iso_codim, Good.sub_price hd.left.scale, mask_swap,
      ← Program.second_cross, price_pull_iso]
  unfold V at eq
  simp only [eq]
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g := fun n => m * d.buzz b i (π n)) (fun _ => dist_nonneg) (fun n => ?_) ?_
  · rw [dist_comm, Real.dist_eq]
    exact (hw hb hb).cost _ v.sound (buzz_nonneg hd ..) (buzz_partial hd hb ha _) (track n)
  · simpa using fine.const_mul m

end Deal

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
