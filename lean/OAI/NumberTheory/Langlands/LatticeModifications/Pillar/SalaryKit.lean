module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Canal.Basins
public import OAI.NumberTheory.Langlands.LatticeModifications.RunCost
import Mathlib.Tactic.Positivity

/-!
# Positive KS

Assemble perturbation and shelves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar
open Cube Mirror Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {H : I → Studio}
variable {Y : Yard} {n : ℕ} {T : Tile Y n} {k : ℕ}

namespace Canal

variable (D : Canal H n)

def meter (c : Cash U) (T : Tile Y n) (S : D.Books Y) (k : ℕ) :=
  D.flow c k (D.mark T S 0) (D.mark T S T.W)

def swell (T : Tile Y n) (k : ℕ) :=
  mass T (k+1) + if k = 0 then 0 else mass T k

lemma sway {c : Cash U} {S : D.Books Y}
    (book : ∀ s, T.Has s → OpenBook Y c (T.z s) (S s))
    (hk : T.At k) {b ax} (p : T.Coherent) (p' : (T.update b ax).Coherent)
    {ε : ℝ} (he : 0 < ε) (hw : ε ≤ T.W)
    (h : ∀ s, T.Has s → T.a s ≤ b s ∧ b s ≤ addC (T.a s) ε) :
    D.meter c (T.update b ax) S k ≤ D.meter c T S k + U.stdHom (ε * swell T k) := by
  let T' := T.update b ax
  let A := D.mark T S
  let B := D.mark T' S
  have i l (hl : T.lo ≤ l) :
      D.rate c l (B 0) (B T.W) ≤ D.rate c l (A 0) (A T.W) + U.stdHom (ε * mass T (l+1)) := by
    have g : c.gap (D.stack l (B 0)) (D.stack l (A 0)) = 0 := by
      apply c.tied; intro s
      have hs := Pumps.layer hl s
      exact (book _ hs).anti
        (Yard.slide (p.room _ hs) p.width le_rfl p.width.le)
        (Yard.slide (p'.room _ hs) p'.width le_rfl p'.width.le)
        (fun x => add_le_add ((h _ hs).1 x) le_rfl)
    apply (c.cost_loss _ (D.stack l (A 0)) _ _ (D.stack _ (A T.W))).trans
    rw [g,add_zero]
    apply add_le_add le_rfl
    rw [stack,stack,c.line_gap,mass,Finset.mul_sum,map_sum]
    apply Finset.sum_le_sum; intro t _
    have ht := Pumps.layer (Nat.le.step hl) t
    exact (book _ ht).tip (p'.room _ ht) he hw (Yard.seed (p.room _ ht) p.width).tick' (h _ ht).2
  unfold meter flow
  rw [swell,mul_add,map_add]
  conv => rhs; rw [add_add_add_comm]
  apply add_le_add (i _ (le_trans hk (Nat.sub_le ..)))
  split
  · simp
  · rename_i h
    have := i _ hk
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
    exact this

lemma meter_repr {c : Cash U} {S : D.Books Y} :
    ∃ f, D.meter c T S k = c.exch f := by
  unfold meter flow
  split
  · rw [add_zero]; exact ⟨_,rfl⟩
  · exact ⟨_,(c.exch_add ..).symm⟩

/-- After a legal raise the tests can be replaced at no higher cost.
Apply the tie estimate there, then absorb both kinds of small errors. -/
lemma raises {c : Cash U} {S : D.Books Y} (p : T.Pairable) (hk : T.At k)
    (move : ∀ b ax, (T.update b ax).Coherent →
       (∀ j, Y.Higher (T.axis j) (ax j)) →
       ∃ (D' : Canal H n) (S' : D'.Books Y),
         D'.Pumps c (T.update b ax) S' ∧ D'.meter c T S' k ≤ D.meter c T S k) :
    U.std (T.W * mass T k) ≤ D.meter c T S k := by
  obtain ⟨f,hf⟩ : ∃ f, D.meter c T S k = c.exch f := D.meter_repr
  have bound (ε) (he : 0 < ε) (hw : ε ≤ T.W) :
      U.stdHom (T.W * drag T k ε - ε * swell T k) ≤ c.exch f := by
    obtain ⟨b,ax,y,g,raise,F,a,tie⟩ := p.perturb ε he
    obtain ⟨D',S',s,m⟩ := move b ax y raise
    rw [map_sub,sub_le_iff_le_add,← hf]
    exact (s.all (k := k) hk p.axes he tie).trans <|
      (D'.sway (T := T) s.book hk p.toCoherent y he hw g).trans (add_le_add m le_rfl)
  rw [hf, ← c.exch_const]
  apply Cash.exch_le_of_forall
  intro δ hd
  rw [c.exch_const]
  let d := T.W * (noise n k * (1+n)) + swell T k
  let ε := min T.W (δ/(|d|+1))
  have he : 0 < ε := lt_min p.width (by positivity)
  have low := bound ε he (min_le_left ..)
  have e : ε*d ≤ δ :=
    (mul_le_mul_of_nonneg_left ((le_abs_self d).trans (le_add_of_nonneg_right zero_le_one)) he.le).trans
      ((le_div_iff₀ (by positivity : 0 < |d|+1)).mp (min_le_right ..))
  refine le_trans ?_ (add_le_add low (le_refl (U.stdHom δ)))
  rw [← map_add]
  apply U.std_le.mpr
  exact (show T.W * mass T k = (T.W * drag T k ε - ε * swell T k) + ε*d by unfold d drag; ring).le.trans
    (add_le_add le_rfl e)

end Canal

namespace Session
variable (A : Session H T)

def duct (r : A.Mixing) : Canal H n where
  X s i := A.bed r i s
  d t s i := inc s t (A.edge r i s t)

lemma sparse (r : A.Mixing) : (A.duct r).Sparse := by
  intro s t h
  exact funext fun i => inc_zero h _

def gazette (r : A.Mixing) : (A.duct r).Books Y :=
  fun s a i => A.lit r i s a

def zone (r : A.Mixing) : Wire H := fun i => (r i).C

abbrev Choices := ∀ j, Mover H (A.P j)

def Active (U : UFrame I) (r : A.Mixing) (x : A.Choices) :=
  ∀ᶠ i in U.f, (r i).Runs (H i).g.rank (fun j => x j i)

namespace Active
variable {A} {r : A.Mixing} {x : A.Choices}

lemma rank (h : A.Active U r x) : WireRank U (A.zone r) :=
  h.mono fun _ hi => hi.one

variable (c : Cash U)

lemma edge {s t j} (h : A.Active U r x) (u : Step s t j) (a b) :
    c.cost (A.gazette r s a) ((A.duct r).d t s) (A.gazette r t b) =
      c.exch (test H Y (x j) (A.f s t j u) (A.S s) (A.S t) a b) := by
  let f : Port H ((A.duct r).X s) ((A.duct r).X t) := fun i =>
    Palet.plug ((r i).send j) (A.f s t j u i)
  have : (A.duct r).d t s = sign s t • f := funext fun i => by
    change inc s t _ = sign s t • f i
    erw [inc_edge u.edge,A.edge_step _ _ u]
  rw [this,c.cost_sign _ _ _ _ u.edge.sign_sq]
  exact c.exch_eq (h.mono fun i hi => hi.cost _ _ _ _)

lemma gap (h : A.Active U r x) (s a b) :
    c.gap (A.gazette r s a) (A.gazette r s b) =
      c.exch (loss H Y (A.S s) a b) :=
  (c.gap_guest h.rank ..).trans (c.exch_loss ..).symm

end Active

variable {A} {c : Cash U} {r : A.Mixing} {x : A.Choices}

lemma Ready.pumpsUpdate (h : A.Ready c) {b ax} (p : (T.update b ax).Coherent)
    (act : A.Active U r x) (job : ∀ j, A.Job c j (x j) (ax j)) :
    (A.duct r).Pumps c (T.update b ax) (A.gazette r) where
  tile := p
  sparse := A.sparse r
  book s hs := (book_guest act.rank).mpr ((book_iff ..).mp (h.shelf s hs))
  carry {s t j e a d} u hs he leap ha hd := by
    have w := job j s t u hs
    rw [show ax j = some e from he,Works] at w
    rw [act.edge c u]
    exact ((c.pays_iff).mp (w.carry a d leap ha hd)).trans (U.std_zero)
  earn {s t j e a d w} u hs he leap hw ha hd := by
    have g := job j s t u hs
    rw [show ax j = some e from he,Works] at g
    rw [act.edge c u]
    exact (c.min_iff).mp (g.mono a d w leap hw ha hd)
  static {s t j a d} u hs he ha hd := by
    have g := job j s t u hs
    rw [show ax j = none from he,Works] at g
    rw [act.edge c u,act.gap,← sub_eq_zero,← c.exch_sub]
    exact ((c.pays_iff).mp (g a d ha hd)).trans (U.std_zero)

lemma Ready.pumps (h : A.Ready c) (act : A.Active U r A.x) :
    (A.duct r).Pumps c T (A.gazette r) :=
  h.pumpsUpdate (b := T.a) (ax := T.axis) h.tile.toCoherent act h.job

open Canal

variable (A) in
def due (r : A.Mixing) (k : ℕ) : I → ℝ :=
  let d l := A.price r l T.a (fun s => addC (T.a s) T.W)
  d k + if k = 0 then 0 else d (k-1)

lemma meter_eq :
    (A.duct r).meter c T (A.gazette r) k = c.exch (A.due r k) := by
  have i : (A.duct r).mark T (A.gazette r) 0 = fun s => A.gazette r s (T.a s) :=
    funext fun s => congrArg (A.gazette r s) (show addC (T.a s) 0 = T.a s from funext fun _ => add_zero _)
  unfold meter flow due
  rw [i]; dsimp only
  split
  · rw [add_zero,add_zero]; rfl
  · exact (c.exch_add ..).symm

lemma budget_iff : A.Budget c r k ↔ c.min (T.W * mass T k) (A.due r k) := by
  rw [mass,Finset.mul_sum]; rfl

variable [BoardKit]

lemma meter_compare {r' : A.Mixing} {x' : A.Choices}
    (h : A.Active U r x) (h' : A.Active U r' x')
    (b : ∀ᶠ i in U.f, ∀ j, (H i).g.Beats (x j i) (x' j i)) :
    (A.duct r').meter c T (A.gazette r') k ≤ (A.duct r).meter c T (A.gazette r) k := by
  rw [meter_eq, meter_eq]
  apply c.exch_le
  filter_upwards [h,h',b] with i hi hi' bi
  unfold due; dsimp only
  apply add_le_add (A.price_le _ _ _ _ hi hi' bi)
  split
  · exact le_rfl
  · exact A.price_le _ _ _ _ hi hi' bi

lemma Ready.budget (h : A.Ready c) (hk : T.At k) (act : A.Active U r A.x) :
    A.Budget c r k := by
  rw [budget_iff,c.min_iff, ← meter_eq]
  apply (A.duct r).raises h.tile hk
  intro b ax p raise
  choose x beats job using fun j => h.raises j _ (raise j)
  let r' : A.Mixing := fun i => Mixer.make fun j => x j i
  have be : ∀ᶠ i in U.f, ∀ j, (H i).g.Beats (A.x j i) (x j i) := eventually_all.mpr beats
  have act' : A.Active U r' x :=
    be.mono fun i bi => BoardKit.make_runs (H i).g.isRank (H i).g.unit_rank fun j => (bi j).rank'
  exact ⟨_,_,h.pumpsUpdate p act' job, meter_compare act act' be⟩

end Session

theorem kit [BoardKit] : Kit where
  won h _ a _ hk := h.budget hk a

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
