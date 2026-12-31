module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Charts
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Single
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Journey
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Far
import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Sensor
import OAI.NumberTheory.Langlands.UltraLimit.UltraTitsBridge

/-! Proof of the chart API. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

open Response

variable {f : Farm P U} {y : f.State} {n : ℕ}
  {p : Nat.Primes} {v w : Visit y}

private lemma journey [Realizable] (hf : f.Fit) (hv : v.Good) (hp : p ∈ P.sig.good)
    {r : v.Route} (hr : r.Tracks p) (hn : 2 ≤ n) (hsize : P.r p < n) :
    ∃ c : Cast v n (P.V p), r.Charts c := by
  obtain ⟨a⟩ := (Realizable.package ..).realization (hf.valid hv)
    (by simpa) (r.valid hp hr) (wireLevel n)
  refine ⟨⟨_, _, a, hf.valid hv⟩, fun j b => r.hit hp hr b j, ?_⟩
  intro d hd e b hb Q
  let rows (t : P.Idx p) := v.row .low (r.addr (fun i => d i + t.val))
  have near (t) : (r.book p).Near .low (rows t) (b t) :=
    r.near hp hr .low (hd t) (hb t)
  have rep := a.sheet (by simpa) b.linearIndependent near e
  have h := UltraLimit.TitsRep.busemann rep (a.seat .low 1) (a.seat .low Q)
  rw [Bath.pt_one] at h
  refine h.congr' (.of_forall fun i => ?_)
  dsimp only
  rw [Pi.one_apply, NNReal.coe_one, one_pow, one_mul, radialEnd_busemann,
    Score2.pairing_eq, Score2.pairing_eq]
  dsimp only [Visit.Route.rate, Date.rate, Stage.cost]
  rw [neg_sub_neg]
  rfl

private lemma common (hp : p ∈ P.sig.good) {r : v.Route} {s : w.Route}
    {c : Cast v n (P.V p)} {c' : Cast w n (P.V p)}
    (hc : r.Charts c) (hc' : s.Charts c')
    (d : I → ℤ) (hd : ∀ t : P.Idx p, f.Reach (fun i => d i + t.val))
    (e : P.Idx p ↪ Fin n)
    (h : ∀ Q, Tendsto (fun i => r.rate d e Q i - s.rate d e Q i) U.f (𝓝 0)) :
    Rigidity.Common (c.engine.graph .low) (c'.engine.graph .low) := by
  obtain ⟨b, hb⟩ := far_basis U.ultra P.valid hp d
  refine ⟨_, b, axis ∘ e, axis_linearIndependent.comp _ e.injective, fun Q => ?_⟩
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique ((hc.rate d hd e b hb Q).sub (hc'.rate d hd e b hb Q)) ?_
  have g := (h Q).sub (h 1)
  rw [sub_self] at g
  exact g.congr' (.of_forall fun _ => sub_sub_sub_comm _ _ _ _)

theorem chartsAPI [Theory] [Realizable] : ChartsAPI where
  dry hf _ hy _ hb _ hn := Farm.Tuned.dry hf hy hn hb
  journey hf _ _ hv _ hp _ hr _ hn hn₂ := journey hf hv hp hr hn hn₂
  common hp _ _ _ _ _ _ hc hc' := common hp hc hc'

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
