module

public import OAI.NumberTheory.Langlands.Rack.Steady
public import OAI.NumberTheory.Langlands.Preserves
public import OAI.NumberTheory.Langlands.BT.LimitDefs
import OAI.NumberTheory.Langlands.BT.Limit
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.Words

/-!
# Passing a joint test at a single row through limits

Weak representatives suffice since gaps and ranks converge. A tight mean
and asymptotic equicontinuity (with eventual uniform bounds) allow
interchanging mean and limit. Thus, to verify joint tests in any LMS,
it suffices to lift each word individually.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Rack

open Filter Topology

variable {I Ω : Type*} [TopologicalSpace Ω]
  {C : I → Ac} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {u : Ultrafilter I} {S : ∀ i, LMS (C i)}
  {a b : ∀ i, Row (C i)} {xs : ∀ i, Ω → S i (a i)} {ys : ∀ i, Ω → S i (b i)}
  {l : Filter I}

namespace Steady

theorem act (hx : Steady l xs) (e : ∀ i, (a i).Iso (b i)) :
    Steady l (fun i s ↦ (S i).act (e i) (xs i s)) :=
  hx.map (fun i ↦ ((S i).isometry_act (e i)).lipschitzWith)

theorem sum (hx : Steady l xs) (hy : Steady l ys) (h : ∀ i, (a i).Same (b i)) :
    Steady l (fun i s ↦ (S i).sum (h i) (xs i s) (ys i s)) :=
  (hx.prodMk hy).map (fun i ↦ (S i).lipschitz_sum (h i))

theorem mul (hx : Steady l xs) (hy : Steady l ys) :
    Steady l (fun i s ↦ (S i).mul (xs i s) (ys i s)) :=
  (hx.prodMk hy).map (fun i ↦ (S i).lipschitz_mul (a i) (b i))

theorem shift (hx : Steady l xs) {J : JensenTest Ω} (hj : J.Regular) {f} (hf : f ∈ J.h) :
    Steady l (fun i s ↦ shift (xs i s) (f s)) :=
  (hx.prodMk (.fixed (hj.continuous hf) (J.bounded hf))).map
    (f := fun _ p ↦ BT.shift p.1 p.2) (K := 1+1)
    (fun i ↦ by simpa using BTMetric.lipschitz_shift (X := S i (a i)))

theorem rank (hx : Steady l xs) : Steady l (fun i s ↦ rk (xs i s)) :=
  hx.map (f := fun _ ↦ rk) (K := 1)
    (fun i ↦ by simpa using BTMetric.lipschitz_rk (X := S i (a i)))

theorem inf (hx : Steady l xs) (z : ∀ i, S i (a i)) :
    Steady l (fun i s ↦ xs i s ⊓ z i) :=
  hx.dom (Eventually.of_forall fun _ _ _ ↦ BTMetric.dist_inf_right_le ..)

end Steady

variable {D : Ac} [Tensor D] [Rows D] {T : LMS D} {A : Row D} {x : Ω → T A}
  {J : JensenTest Ω} {g : ∀ i, Gens (S i) Ω}

/-- Single-family Jensen conclusions. -/
structure Tested (J : JensenTest Ω) (x : Ω → T A) : Prop where
  cont : Continuous x
  bounded : HasBound x
  rank : J.source (fun s ↦ rk (x s)) = rk (x J.center)
  test (z : T A) : gap (x J.center) z ≤ J.source (fun s ↦ gap (x s) z)

lemma Tested.joint {g' : Gens T Ω}
    (h : ∀ ⦃B⦄ ⦃y : Ω → T B⦄, In J T g' y → Tested J y) : Joint J T g' where
  bounded hx := (h (.var hx)).bounded
  rank hx := (h (.var hx)).rank
  test hx := (h hx).test

lemma tested_limit (hj : J.Regular) (jg : ∀ᶠ i in u, Joint J (S i) (g i))
    (L : BT.Limit u (fun i ↦ S i (a i)) (T A))
    (h : Steady u xs)
    (r : ∀ s, L.Rep (fun i ↦ xs i s) (x s))
    (w : ∀ᶠ i in u, In J (S i) (g i) (xs i)) :
    Tested J x := by
  have cb : Continuous x ∧ HasBound x := by
    refine h.limit fun s t M e ↦ ?_
    obtain ⟨d,hd⟩ := (r s).bounded.exists_tendsto_dist (r t).bounded
    exact ((r s).dist_le (r t) hd).trans (le_of_tendsto hd e)
  have eq : J.source (fun s ↦ rk (x s)) = rk (x J.center) := by
    refine tendsto_nhds_unique
      (Steady.tendsto_mean J.center h.rank hj.tight fun s ↦ L.tendsto_rk (r s)) ?_
    refine (L.tendsto_rk (r J.center)).congr' ?_
    filter_upwards [jg,w] with i j hw
    exact (j.rank_word hw).symm
  refine ⟨cb.1,cb.2,eq,fun z ↦ ?_⟩
  obtain ⟨q,hq⟩ := L.surj z
  simp only [gap,Mean.sub]
  refine le_of_tendsto_of_tendsto
    ((L.tendsto_rk (r J.center)).sub (L.tendsto_rk (L.rep_inf (r J.center) hq)))
    ((Steady.tendsto_mean J.center h.rank hj.tight (fun s ↦ L.tendsto_rk (r s))).sub
      (Steady.tendsto_mean J.center (h.inf q).rank hj.tight
        (fun s ↦ L.tendsto_rk (L.rep_inf (r s) hq)))) ?_
  filter_upwards [jg,w] with i j hw
  simpa only [gap,Mean.sub] using j.test hw (q i)

lemma steady_limit_finite [Finite Ω] [DiscreteTopology Ω]
    (L : BT.Limit u (fun i ↦ S i (a i)) (T A))
    (r : ∀ s, L.Rep (fun i ↦ xs i s) (x s)) :
    Steady u xs := by
  refine .finite fun s t ↦ ?_
  obtain ⟨d,hd⟩ := (r s).bounded.exists_tendsto_dist (r t).bounded
  exact ⟨_,hd.eventually (ge_mem_nhds (lt_add_one d))⟩

end OAI.NumberTheory.Langlands.Rack
