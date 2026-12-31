module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Bound
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Swing
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Length

/-! Sweep via Dials + numeric bounds. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum

set_option autoImplicit false
open scoped Ac

open PIT Supply Dust

variable {I : Type} {M : Machine I} {i : I} (t : Tick M i)
  {ℓ : Lamp (M.bench i)}

local notation "CF" => (Tokens → Cell Badge)

variable {p r : Pkt (M.N i) Grade}

variable {t} {cap ε : ℝ}
  (h : t.Valid ℓ cap ε)
  (hp : t.Fits p)

private def weights : Loads cap p.idx where
  wt j := (M.bench i).rank (p.term j).aux
  vol j := t.target (word (p.term j))
  okay _ := (M.bench i).rank_nonneg _
  bound j := (le_abs_self _).trans (h.bound (hp.dom j))

private theorem loaded (X : CF) (s : ℝ)
    (ok : ∀ P, t.dom P → t.Near P ε (X P) s) :
    Loaded (weights h hp) ε s (mass t X p) := by
  refine ⟨fun j => (M.bench i).rank (t.w.v (X (word (p.term j)))),
          fun j => ok _ (hp.dom j), ?_⟩
  rw [mass, rankBipro ℓ.eye]
  exact Finset.sum_congr rfl fun j _ => (M.bench i).rank_tensor (p.term j).aux _

private def fare (s : ℝ) {X : CF} (g : rows t X p r)
    (ok : ∀ P, t.dom P → t.Near P ε (X P) s) :
    Fare (weights h hp) ε s where
  size := mass t X p
  cost := toll t X ℓ g
  pos := ℓ.eye.cost_nonneg _
  le := ℓ.eye.cost_le_src _
  size_loaded := loaded h hp X s ok

include h in
private theorem result [BoundLaw] (hc : 1 ≤ cap) (he : 0 < ε) (he' : ε ≤ 1)
    {q : Bool → Pkt (M.N i) Grade}
    (paid : ∀ a, t.Paid a (q a) ε)
    (dials : Dials t ℓ) : t.Sweeps ℓ cap ε q := by
  have : ∀ a, Nonempty (q a).idx := fun a =>
    (paid a).unique.map (fun u => u.default)
  let j (a) : (q a).idx := (this a).some
  have hj (a) := (M.bench i).rank_nonneg ((q a).term (j a)).aux
  constructor
  · intro a p hp
    rw [dials.rank hp (paid a) (j a)]
    exact BoundLaw.bill hc he he'
      (loaded h hp (t.start a) _ fun _ hP => (h.fee hP).start a)
      (h.rate_pos a) (hj a) ((paid a).norm (j a))
  · intro p r f hp hr
    obtain ⟨d⟩ := dials.has f hp hr
    let x (a) := fare h hp (t.rate a) (d.start a) fun _ hP => (h.fee hP).start a
    let L (k) := fare h hp (t.rx k) (d.bead k) fun _ hP => (h.fee hP).bead k
    have path (a) : PathCase (wt M i r) t.rx L (x a) :=
      ⟨h.rate_pos a, h.ratio a,
        fare h hp _ (d.wide a) (fun _ hP => (h.fee hP).wide a),
        d.flickStart h hp hr a, d.flickBead h hp hr a⟩
    have hw : 0 ≤ wt M i r := Finset.sum_nonneg fun _ _ => (M.bench i).rank_nonneg _
    rw [d.cost (paid false) (j false), d.cost (paid true) (j true)]
    exact BoundLaw.bound hc he he' hw h.pos t.rx h.rx_pos L
      (x false) (x true) (path false) (path true) (hj false) (hj true)
      ((paid false).norm (j false)) ((paid true).norm (j true))

theorem passage [BoundLaw] [DialLaw] : Sweep where
  ok hc he he' h paid :=
    result h hc he he' paid (DialLaw.dials h.toGood)

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum
