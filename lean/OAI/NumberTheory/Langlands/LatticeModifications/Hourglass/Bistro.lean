module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Vial.Dose
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Vial.Server

/-! Cell families at each Tick give matrices, compatible with the vertical transitions
and computing actual costs after paid shifts. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Vial

open scoped Ac
set_option autoImplicit false

open PIT Supply Dust Pendulum

variable {I : Type} {M : Machine I} {i : I} {t : Tick M i} {ℓ : Lamp (M.bench i)} (G : t.Good ℓ)

variable {p q r : Pkt (M.N i) Grade} (f : Mat (M.R i) (M.bench i).A p r)

private def menu (X : Tokens → Cell Badge) : rows t X p r :=
  fun j k => serve (M.bench i).A (f.at j k).arr (dose G _ _ _)

private theorem vertical (hp : t.Fits p) (hr : t.Fits r)
    {X : Tokens → Cell Badge} {a : Bool} {U : Cell Badge}
    (v : ∀ P, t.Says P → Join (X P) U (t.wide a P))
    (w : ∀ P D Q, t.Continues P D Q → Join (X P) (t.cell D) (X Q)) :
    Across t _ _ U (menu G f X) (menu G f (t.wide a)) := by
  intro _ _ g j k
  have x := hp.dom j
  have y := hr.dom k
  have s := G.speech y
  refine across _ _ (dose_join G _ (v _ (G.speech x)) (v _ s) (s.fits _) ?_) g
  intro D d
  have c := G.continues x y (deg_cat (by rw [d, hp.deg, hr.deg, add_sub_cancel]))
  exact ⟨w _ _ _ c, c.wide _⟩

private abbrev slots (p : Pkt (M.N i) Grade) :=
  Slots.std fun j => M.base i (p.term j)

private theorem entry (j k) :
    (slots p).entry (slots r) (M.fire i f) j k = Ent.eval (f.at j k) :=
  entry_matrix _ _ (fun j k => Ent.eval (f.at j k)) j k

set_option backward.isDefEq.respectTransparency.types false in
private theorem wl (z : q.idx) (j k) :
    (f.wl q).at (z, j) (z, k) = Ent.wl (q.term z) (f.at j k) := by
  simp only [Mat.at, Mat.wl, onlyAt, dite_true]

section Paid

variable {a : Bool} {ε : ℝ} (h : t.Paid a q ε) (z : q.idx)

private def pair (p : Pkt (M.N i) Grade) : p.idx ≃ (q.mul p).idx where
  toFun j := (z, j)
  invFun j := j.2
  left_inv _ := rfl
  right_inv := by
    let := h.unique.some
    rintro ⟨k, j⟩
    cases Subsingleton.elim k z
    rfl

include G h in
private theorem plus (hp : t.Fits p) (j) :
    deg (t.ctx a ∪ word (p.term j)) = (q.term z).g + (p.term j).g := by
  rw [deg_union ((G.speech (hp.dom j)).disjoint _), h.deg z, hp.deg]

private def arc (hp : t.Fits p) (j) :
    IsoA ((M.bench i).F (M.base i ((q.mul p).term (z, j))))
      ((M.bench i).F ((q.term z).aux ⊗ₒ node t (t.start a) p j)) :=
  bend _ _ (index G _ ((G.speech (hp.dom j)).sub a) (plus G h z hp j))

include h in
private theorem cost (hp : t.Fits p) (hr : t.Fits r) :
    ℓ.eye.cost (M.fire i (f.wl q)) =
      (M.bench i).rank (q.term z).aux * toll t _ ℓ (menu G f (t.start a)) := by
  rw [toll, mul_comm, ← Bench.Eye.cost_wl]
  refine Slots.cost_match ((slots _).reindex (pair h z p)) ((slots _).reindex (pair h z r))
    ((Slots.std (node t (t.start a) p)).wl (q.term z).aux)
    ((Slots.std (node t (t.start a) r)).wl (q.term z).aux)
    _ _ _ (arc G h z hp) (arc G h z hr) ?_
  intro j k
  erw [Slots.entry_reindex, entry, Slots.entry_wl, entry_matrix]
  simp only [pair, Equiv.coe_fn_mk, wl, arc]
  have u : (r.term k).g - (p.term j).g + ((q.term z).g + (p.term j).g) =
      (q.term z).g + (r.term k).g := by rw [add_left_comm, sub_add_cancel]
  exact shifted _ _ _ _ _ u (dose_mul G u ((G.speech (hp.dom j)).sub _)
    ((G.speech (hr.dom k)).sub _) (plus G h z hp j) (plus G h z hr k))

end Paid

include G in
private theorem service : Dials t ℓ where
  has f hp hr := ⟨{
    start a := menu G f (t.start a)
    wide a := menu G f (t.wide a)
    bead j := menu G f (t.bead j)
    push a := vertical G f hp hr (fun _ s => s.push a) (fun _ _ _ c => c.start a)
    pull a j := vertical G f hp hr (fun _ s => s.pull a j) (fun _ _ _ c => c.bead j)
    cost h z := cost G f h z hp hr
  }⟩
  rank {p a q ε} hp h z := by
    rw [mass, ← Bench.rank_tensor]
    exact Slots.rank_match ((slots _).reindex (pair h z p))
      ((Slots.std (node t (t.start a) p)).wl (q.term z).aux) (arc G h z hp)

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Vial

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

public theorem bistro : Pendulum.DialLaw :=
  ⟨fun v => Vial.service v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
