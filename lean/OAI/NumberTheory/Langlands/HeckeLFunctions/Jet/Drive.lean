module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Cart
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.GearMotion
import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Hall.Dispatch

/-!
# Seed criterion via spinning and turning
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ED ArithmeticIntersections Arith Scope FundamentalCurve Pairing Forms Filter

variable [Division]
  {C : Ac.{0}} [Tensor C] {S T O : Scope C}
  {k : Type} [Field k] [Algebra K0 k] [Points k] [Points.FramesAPI k]
  {R : Arith} {P : O.Paint R} {d n : ℕ} {U : Studio T k}
  {V : U.Venue S n} {i j : Fin n} {e : O.Shift T}
  {v : V.Valid} {a : v.hall.Action}
  {m : Metering U.K}

lemma cart_fits (u : U.Valid) (ha : a.Sync) (x : Axle V P e i)
    {s : Shoot V.k₀ P d} {r : Cart U s} {z δ} (hr : r.Runs e m z δ) :
    (r.seed x a).Fits m i z δ := by
  refine ⟨hr.rat, ?_, hr.remainder⟩
  intro b
  have rat : U.W.rat (e.arr (s.q.op b)) :=
    (u.good.pres r.word).rat_iff.mp <| by rw [hr.put]; exact hr.rat _
  change a.axis i (r.alg b) = _
  apply (ha.axis i (hr.rat b)).eq
  rw [← hr.put]
  exact Studio.Hall.Valid.projects_single u (B := v.hall) (w := r.word)
    (x.single _ rat) rat

theorem drives (u : U.Valid) (ha : a.Sync) {π : Iris R}
    (g : Spins e V.k₀ P π U m) (h : Turns V P e π) :
    (v.colors a).Seeds m := by
  intro t δ ε hd he
  obtain ⟨x,y,hf⟩ := h t.i t.j t.p.ne
  obtain ⟨s,hs,s₁⟩ := g _ t.B_pos t.fu.bound
  obtain ⟨p,hp,p₁⟩ := g _ t.B_pos t.fv.bound
  obtain ⟨l,c,s₂,p₂⟩ := ((expensive hf hs hp t.c t.B_pos he).and
    ((s₁ hd).and (p₁ hd))).exists
  obtain ⟨r,hr,_⟩ := s₂ ∅
  obtain ⟨q,hq,ne⟩ := p₂ r.word.rows
  refine ⟨r.seed x a, q.seed y a, cart_fits u ha x hr, cart_fits u ha y hq,
    ?_, fun J => c (jam_touch x y r q J)⟩
  change Disjoint r.word.rows (U.pool.single _ _ q.tag).rows
  rwa [Shadow.Pool.Word.rows_single _ q.row q.tag, Finset.disjoint_singleton_right]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
