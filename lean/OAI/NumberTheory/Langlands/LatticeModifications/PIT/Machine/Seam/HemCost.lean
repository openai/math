module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Regear
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.PowerRetract

/-!
# Cost of omitting signed solutions after the tie

Although our inclusion on signed pages is not a priori an isomorphism, it
is full up to vanishing cost on every live marked packet. The estimate only
uses that both gears are independently positive (i.e. satisfy the vacuum
laws) and agree on plain pages. Replace a marked word by a plain principal;
the vacuum rank comparison at each gear and the agreement on plain pages
imply the two marked ranks are close **even when their volume functions
weren't assumed identical**.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Seam
open Supply Filter
open scoped Ac Topology

private theorem keep {F : Face} {K : Kit} {R} {A X : Tokens} {m}
    (t : TestWord F K R A m) (e : Principal A X) :
    TestWord F K R X m where
  valid := e.subset.trans t.valid
  fits := t.fits.mono e.subset
  supp := e.width.symm ▸ t.supp
  nonneg := e.width.symm ▸ t.nonneg
  bound c := by unfold Tokens.widthR; rw [e.width]; exact t.bound c
  slots := t.slots
  marked := t.marked.mono e.subset (by
    intro q h
    obtain ⟨_, _, rfl⟩ := Marker.mem_word.mp h
    exact e.marks _ (t.marked.subset h) _ _ rfl)

variable {I : Type} {M : Machine I} {r : M.Gearing} {f : M.Seam r} {s : Station I}

def Beam (s : Station I) (M : Machine I) (p : Lamps M) : Prop :=
  ∃ vol, Positive s.U s.K s.F s.s M.book (fun i => (p i).cost) vol

private theorem four {x y z w a b r ε : ℝ} (hr : 0 < r)
    (x₁ : |x/r - a| ≤ ε/4) (x₂ : |z/r - a| ≤ ε/4)
    (y₁ : |y/r - b| ≤ ε/4) (y₂ : |w/r - b| ≤ ε/4) (e : z = w) :
    |x - y| ≤ ε * r := by
  subst w
  rw [← div_le_iff₀ hr, ← abs_of_pos hr, ← abs_div, sub_div]
  rw [abs_le] at *
  constructor <;> linarith

variable {p : Lamps M}

private theorem rates (g : f.Works s)
    (a : Beam s M p) (b : Beam s (M.regear r) p) (R : ℝ) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ i in s.U.f, ∀ A m, TestWord s.F (s.K i) R A m →
      |(M.bench i).rank ((M.R i).v (deg A)) - (M.bench i).rank ((r i).v (deg A))| ≤
        ε * (s.s i).unit m := by
  obtain ⟨_,a⟩ := a
  obtain ⟨_,b⟩ := b
  obtain ⟨_, -, _, ta⟩ := a.checks R (ε/4) 1 (by positivity) one_pos
  obtain ⟨_, -, _, tb⟩ := b.checks R (ε/4) 1 (by positivity) one_pos
  filter_upwards [g, ta, tb] with i gi ai bi A m t
  obtain ⟨X,e⟩ := Tokens.has_principal t.nonneg
  have u := keep t e
  have w : X.widthR = A.widthR := by unfold Tokens.widthR; rw [e.width]
  have ax := ai.rank u
  have bx := bi.rank u
  rw [w] at ax bx
  exact four ((s.s i).unit_pos m) (ai.rank t) ax (bi.rank t) bx
    ((M.bench i).rank_eq ((M.bench i).F.iso (gi.2.2 X u.valid e.plain).iso))

private theorem marked_range {p : Sheet M.N Idle} {m : I → Marker}
    (h : Marked s m p) (l : s.F.White p.tag.width) :
    ∃ R, ∀ᶠ i in s.U.f, ∀ j,
      deg (word ((p.box i).term j)) = ((p.box i).term j).g ∧
      TestWord s.F (s.K i) R (word ((p.box i).term j)) (m i) := by
  have a := h.approaches
  obtain ⟨n,b⟩ := bounded_col a.current a.tendsto
  refine ⟨n, ?_⟩
  filter_upwards [a.current, a.le, b, h.allowed.valid, h.allowed.fits, h.term, h.badge]
    with i supp le b val fit t badge j
  have sub : word ((p.box i).term j) ⊆ p.box.use i :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩
  exact ⟨(t j).1, {
    valid := sub.trans val
    fits := fit.mono sub
    supp := by rwa [(t j).2]
    nonneg := by rw [(t j).2]; exact l.nonneg.trans le
    bound c := by
      unfold Tokens.widthR; rw [(t j).2]
      exact_mod_cast (le_abs_self _).trans (b c)
    marked := badge.1 j
    slots := badge.2.1.1 }⟩

private theorem sum_bound (B : Bench) (R S : Graded B.N Grade) (p : Pkt B.N Grade) {x : ℝ}
    (h : ∀ j, |B.rank (R.v (p.term j).g) - B.rank (S.v (p.term j).g)| ≤ x) :
    |B.rank (p.val R) - B.rank (p.val S)| ≤
      x * (∑ j, B.rank (p.term j).aux) := by
  simp only [Pkt.val, Atom.val, Bench.Box.rank_bipro, B.rank_tensor,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (B.rank_nonneg _), mul_comm x]
  exact mul_le_mul_of_nonneg_left (h j) (B.rank_nonneg _)

theorem gap (g : f.Works s) (a : Beam s M p) (b : Beam s (M.regear r) p)
    {q : Sheet M.N Idle} (l : Lit s (bareHead s.F) q) :
    Tendsto (fun i => (M.bench i).rank (M.value q.box i) -
      (M.bench i).rank ((M.regear r).value q.box i)) s.U.f (𝓝 0) := by
  obtain ⟨⟨m,h⟩,l⟩ := l
  obtain ⟨R,t⟩ := marked_range h l
  obtain ⟨c,u⟩ := h.mass
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  filter_upwards [t, u, rates g a b R (div_pos hε hc)] with i ti ui w
  rw [Real.dist_eq, sub_zero]
  refine (sum_bound (M.bench i) (M.R i) (r i) (q.box i)
    (x := ε / (|c| + 1) * s.unit m i) ?_).trans_lt ?_
  · intro j
    rw [← (ti j).1]
    exact w _ _ (ti j).2
  · rw [mul_assoc, mul_comm (s.unit ..)]
    exact (mul_lt_mul_of_pos_left
      ((ui.trans (le_abs_self c)).trans_lt (lt_add_one _)) (div_pos hε hc)).trans_eq
      (div_mul_cancel₀ _ hc.ne')

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Seam
