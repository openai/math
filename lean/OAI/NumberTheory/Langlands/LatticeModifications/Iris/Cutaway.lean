module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.TransferCost
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Flicker
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Bobbin
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Reveal
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Display
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Editing the projection into an actual movie

Years at the target use a literal word (bobbin). Some cells may be dropped,
provided their target tests can be replaced by empty conditions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open Custodian PIT Supply Filter
open scoped Ac Topology ENNReal

variable {I : Type} {M : Machine I} {L : Lamps M}
  {h : Holders L} {U : UFrame I} {W : ℝ}
  {X Y E : Cord (desk U h W)} {A : I → Tokens} {J : Type}

/-- Actual movie data. Target wire is the word. -/
structure Cutaway (X E : Cord (desk U h W)) (A : I → Tokens) (J : Type) where
  keep : Finset J
  run : ∀ i, J → Mor (X.wire i) (M.V i (A i) ⊗ₒ E.wire i)
  target : J → Bool → Receipt h A

namespace Cutaway
variable (t : Cutaway X E A J)

abbrev movie (i : I) : Movie (L i) t.keep where
  X := X.wire i
  Y := M.V i (A i) ⊗ₒ E.wire i
  run j := t.run i j
  target j b := (L i).wr ((h i).showCut (t.target j b i)) (E.wire i)

variable (p : Projection X Y E J) (w : Bobbin Y A)

set_option backward.isDefEq.respectTransparency.types false in
structure Faithful : Prop where
  subset : t.keep ⊆ p.cells
  run : ∀ᶠ i in U.f, ∀ j ∈ t.keep, t.run i j = p.run j i ≫ₐ w.m i ▷ₐ _
  kept (j) (hj : j ∈ t.keep) (b) : Y.Close (w.wind (t.target j b)) (p.mask j b)
  dropped (j) (hj : j ∈ p.cells) (hk : j ∉ t.keep) (b) : Y.Close ⊤ (p.mask j b)

set_option backward.isDefEq.respectTransparency.types false in
open Classical in
def read (j : J) (b : Bool) : Y.Cut :=
  if j ∈ t.keep then w.wind (t.target j b) else ⊤

def test (b : Bool) : X.Cut :=
  p.back fun j => t.read w j b

variable {t p w}
variable (k : t.Faithful p w)
include k

lemma faithful_close (j) (hj : j ∈ p.cells) (b) : Y.Close (t.read w j b) (p.mask j b) := by
  unfold read
  split
  · exact k.kept _ ‹_› _
  · exact k.dropped _ hj ‹_› _

omit k in
private lemma kept_inf (keep : Finset J) {s : Finset J} {K : Type*} [SemilatticeInf K] [OrderTop K]
    (f : J → K) (g : keep → K) [Fintype (keep : Type)] (h : keep ⊆ s)
    (kept : ∀ j : (keep : Type), f j.val = g j) (drop : ∀ j, j ∉ keep → f j = ⊤) :
    s.inf f = Finset.univ.inf g := by
  apply le_antisymm
  · refine Finset.le_inf fun j _ => ?_
    rw [← kept]
    exact Finset.inf_le (h j.property)
  · refine Finset.le_inf fun j _ => ?_
    by_cases hj : j ∈ keep
    · exact (Finset.inf_le (Finset.mem_univ (⟨j,hj⟩ : keep))).trans_eq
        (kept _).symm
    · rw [drop j hj]
      exact le_top

variable (d : Instruments U h W)
include d

lemma shown (b : Bool) :
    ∀ᶠ i in U.f, (h i).showCut (t.test p w b i) = (t.movie i).test b := by
  filter_upwards [d.live,k.run] with i l r
  rw [test, Projection.back, Finset.inf_apply, l.finmeet, Movie.test]
  let := Fintype.ofFinite (t.keep : Type)
  apply kept_inf
  · exact k.subset
  · intro j
    rw [read, ite_eq_left j.property]
    change _ = ((L i).eval.map (t.run i j)).pull _
    rw [r _ j.property]
    exact l.pull_framed ..
  · intro j hj
    rw [read, ite_eq_right hj]
    change (h i).showCut ((h i).c.comap _ ((h i).c.wr ⊤ _)) = _
    rw [Palet.wr_top, Palet.comap, Mor.pull_top, l.top]

lemma cost_bound :
    ∀ᶠ i in U.f, (t.movie i).cost ≤
      gap ⊤ (t.test p w false i) / (h i).width +
      gap (t.test p w true i) (X.slice W i) / (h i).width := by
  filter_upwards [d.live, shown k d false, shown k d true] with i l hi lo
  unfold Movie.cost
  rw [← hi, ← lo, ← show_slice X d.pos l, ← l.top]
  exact add_le_add (Holders.show_bound l.toValid (l.sal _) (l.sal _))
    (Holders.show_bound l.toValid (l.sal _) (l.sal _))

set_option backward.isDefEq.respectTransparency.types false in
lemma budget {r : ℝ} {u : I → ℝ} (hu : X.unit =ᶠ[U.f] u)
    (l : p.Levels W) (wx : X.Weighs r) :
    Bud.lot U (fun i => W * ((t.movie i).cost / u i)) ≤
      Bud.bill U (W*r) - X.loss ⊤ (p.test true) := by
  have e := p.expense l d.ready d.pos.le wx (t.read w) (faithful_close k)
  refine le_trans ?_ e.le
  unfold Cord.loss Desk.price
  rw [← Bud.lot_add]
  apply Bud.lot_mono
  filter_upwards [cost_bound k d, hu, wx.pos] with i b unit pos
  rw [← unit, scale_price, scale_price,
    ← mul_add, ← add_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b pos.le) d.pos.le

omit k d in
private lemma limit {f : I → ℝ≥0∞} {c : ℝ≥0∞}
    (z : ∀ᶠ i in U.f, f i ≤ c) : limUnder U.f f ≤ c := by
  obtain ⟨r,_,hr⟩ := isCompact_univ.ultrafilter_le_nhds
    (U.ultra.map f) (by simp)
  have h : Tendsto f U.f (𝓝 r) := hr
  rw [h.limUnder_eq]
  exact le_of_tendsto h z

set_option backward.isDefEq.respectTransparency.types false in
lemma limit_score {r : ℝ} {u : I → ℝ} (hu : X.unit =ᶠ[U.f] u)
    (l : p.Levels W) (wx : X.Weighs r) (ε : ℝ)
    (pay : Bud.bill U (W*r - W*ε) < X.loss ⊤ (p.test true)) :
    limUnder U.f (fun i => ENNReal.ofReal ((t.movie i).cost / u i)) ≤
      ENNReal.ofReal ε := by
  rw [map_sub, sub_lt_comm] at pay
  have g := (budget k d hu l wx).trans_lt pay
  rw [← Bud.lot_const] at g
  exact limit ((Bud.tiny_lt g).mono fun _ h => ENNReal.ofReal_le_ofReal
    ((lt_of_mul_lt_mul_left h d.pos.le).le))

end Cutaway
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
