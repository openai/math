module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.H1Statement
public import OAI.NumberTheory.Transcendence.Arith.LocalTate.Base

import OAI.NumberTheory.Transcendence.MumfordTate.JLift.H1Boundary

/-!
# Positive slope H¹ via a cup argument

After the boundary bound, we need a large space of minus cocycles
pairing trivially with plus space. The residual inequality then
forces saturation of the boundary bound.

* Slopes < 1: take complementary period, and minus space from
  the same boundary bound. Vanishing of cup uses jet interpolation.
* Slopes ≥ 1: take ordinary coboundaries. The dimension of the
  minus invariant space is exactly the gain from Kummer logarithms
  at slope 1, and zero for larger slopes.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.H1

open Arith.Local Deep Matrix Model Period Module
open Arith

variable {p : ℕ} [Fact p.Prime] {M : Model p} {h : ℕ}
variable {w : Type} [Fintype w] [DecidableEq w]
variable {G : Subgroup (GQp p)} {d : ℤ}

local notation "D" => (w → M.E h)
local notation "X" => (w → M.C h)

namespace Rep

variable (W : Rep M h G w) (l : Log p)

variable [NeZero h]

/-! ### Complementary periods -/

/-- A cochain in degree h cycles, whose differential is the
t-period times the cup, trivializes the cup as long as the
mod-t jets can be made zero. -/
private lemma cup_trivial (U : Rep M h G w)
    (x y : G → D)
    (b : G → M.C h) (cb : Continuous b)
    (hb : ∀ g, M.Homogeneous h (b g))
    (hj : ∀ i, ∃ a, ∀ g, jet M i 1 (b g) = BT.act g.val a - a)
    (db : ∀ g k : G, g.val • b k - b (g*k) + b g =
      (T M h).put (x g ⬝ᵥ U.op g (y k))) :
    U.Cup x y := by
  choose a ha using hj
  obtain ⟨z,hz,he⟩ := (T M h).interpolate a
  let c (g : G) := b g - (g.val • z - z)
  have cc : Continuous c := cb.sub ((continuous_subtype_val.smul continuous_const).sub continuous_const)
  have hc (g) : M.Homogeneous h (c g) := (hb g).sub ((hz.act _).sub hz)
  have hj' (g i) : jet M i 1 (c g) = 0 := by
    unfold c
    rw [map_sub, ha, map_sub, jet_act, ← show jet M i 1 z = a i from he i, sub_self]
  choose f hf using fun g => (T M h).put_range _ (hc g) (hj' g)
  refine ⟨f, ?_, fun g k => ?_⟩
  · rw [(T M h).put_embedding.continuous_iff]
    rwa [show (T M h).put ∘ f = c from funext hf]
  have he' : LocalTate.χ g.val • f k = (T M h).alpha g.val * f k := by
    rw [alpha_T, ← Algebra.smul_def]; rfl
  apply (T M h).put_injective
  rw [map_add, map_sub, he', ← act_put _ _ _ (U.fixes g _), hf, hf, hf, ← db]
  simp only [c, Subgroup.coe_mul, smul_sub, mul_smul]
  abel

section

variable (L : Period M h d) (S : Period M h (h-d))

omit [DecidableEq w] [NeZero h] in
private lemma jet_dot (i : ZMod h) (u v : X) :
    jet M i 1 (u ⬝ᵥ v) = jetVec M i 1 u ⬝ᵥ jetVec M i 1 v :=
  (vec_dot _ u v).symm

private lemma low_cup (hd : 0 < d)
    (prod : L.τ * S.τ = (T M h).τ) (comp : ∀ i, L.r i + S.r i = 1)
    (x) (hx : x ∈ W.P L) (y) (hy : y ∈ W.dual.B l S) :
    (W.dual.plus S).Cup x y := by
  let z g := L.V (x g)
  have hz : W.Good d z := hx
  obtain ⟨v,hv,he⟩ : ∃ v, Sect (h-d) v ∧ ∀ g, S.V (y g) = W.dual.act g v - v := by
    rw [mem_B, mem_solved] at hy
    obtain ⟨v,a,hv,-,ha,he⟩ := hy
    refine ⟨v, hv, fun g => ?_⟩
    simpa only [ha (by omega), map_zero, smul_zero, add_zero] using he g

  refine cup_trivial _ x y (fun g => -(z g ⬝ᵥ W.dual.act g v)) ?_
    (fun g => ?_) (fun i => ?_) (fun g k => ?_)
  · exact (hz.cont.dotProduct (slice_continuous (fun g v => W.dual.act g v)
      W.dual.act_continuous v)).neg
  · simpa using ((hz.sect g).dot (W.dual.act_sect g hv)).neg

  · by_cases hi : 1 ≤ L.r i
    · have h0 (g) : jetVec M i 1 (z g) = 0 := L.jet_V_short _ _ _ hi
      exact ⟨0, fun g => by rw [map_neg, jet_dot, h0, zero_dotProduct, neg_zero, map_zero, sub_self]⟩
    have hi' : 1 ≤ S.r i := by specialize comp i; omega
    have hv' (g) : W.dual.actJ i 1 g (jetVec M i 1 v) = jetVec M i 1 v := by
      rw [← sub_eq_zero, ← jet_equiv, ← map_sub, ← he, S.jet_V_short _ _ _ hi']
    obtain ⟨u,hu⟩ := hz.mod_t i
    refine ⟨-(u ⬝ᵥ jetVec M i 1 v), fun g => ?_⟩
    rw [map_neg, jet_dot, hu, jet_equiv, sub_dotProduct, actJ_dot, hv', map_neg]
    abel
  · rw [smul_neg, ← W.act_dot, ← W.dual.act_mul, hz.mul, add_dotProduct,
      ← V_dot L prod, ← W.dual.period_equiv, he, map_sub, ← W.dual.act_mul, dotProduct_sub]
    unfold z
    abel

private lemma low_local (hu : W.Unram) (hd : 0 < d) (lt : d < h)
    (prod : L.τ * S.τ = (T M h).τ) (comp : ∀ i, L.r i + S.r i = 1)
    (bound : Bound (W.plus L) (W.dual.plus S)) :
    W.Goal l d := by
  have ne : h - d ≠ (h : ℤ) := by omega
  refine W.close l L _ hu hd (fun e => (lt.ne e).elim) bound (W.dual.B l S)
    (fun y hy => W.dual.plus_crossed S y (W.dual.B_le l S hy))
    (W.low_cup l L S hd prod comp) ?_
  intro fd
  have lower := W.dual.lower l S hu.dual (sub_pos.mpr lt) (fun e => (ne e).elim)
  refine le_trans ?_ (Nat.add_le_add le_rfl lower)
  rw [target, target]
  refine le_trans ?_ (Nat.add_le_add (Nat.le_add_right ..) (Nat.le_add_right ..))
  apply le_of_eq
  generalize Lc : L.Active.card = a
  generalize Sc : S.Active.card = b
  have e : a + b = h := by rw [← Lc, ← Sc]; exact active_sum comp
  -- Avoid rewriting h under dependent types (all occurrences now numbers).
  rw [← e]
  ring

end

section
variable {H : Subgroup (GQp p)} (i : H ≤ G) (hH : IsOpen (H : Set (GQp p)))

private lemma res_plus (L : Period M h d) :
    (W.plus L).res i hH = (W.res i hH).plus L := rfl

omit [NeZero h] in
private lemma res_dual :
    W.dual.res i hH = (W.res i hH).dual := rfl

end

private lemma low_case [LocalTate.Residual] (hu : W.Unram) (hd : 0 < d) (lt : d < h) :
    W.Goal l d := by
  obtain ⟨L,S,prod,comp⟩ := low M h hd lt
  obtain ⟨H,i,b⟩ := shrink_bound (W.plus L) (W.dual.plus S)
  rw [res_plus, res_plus, res_dual] at b
  exact W.shrink l hu hd H i (low_local _ l L S (hu.res i _) hd lt prod comp b)

/-! ### Unit and larger slopes -/

private def delta : D →ₗ[ℚ_[p]] (G → D) where
  toFun v g := W.op g v - v
  map_add' _ _ := funext fun _ => by simp only [map_add, Pi.add_apply]; abel
  map_smul' _ _ := funext fun _ => by simp [smul_sub]

omit [NeZero h] in
private lemma delta_apply (v g) : W.delta v g = W.op g v - v := rfl

private lemma dim_delta :
    finrank ℚ_[p] W.delta.range + finrank ℚ_[p] W.fixed = Fintype.card w * h := by
  have ker : W.delta.ker = W.fixed := by
    ext v
    simp [LinearMap.mem_ker, funext_iff, delta_apply, sub_eq_zero, mem_fixed]
  rw [← ker, LinearMap.finrank_range_add_finrank_ker, dim_D]

omit [NeZero h] in
private lemma delta_crossed (y) (hy : y ∈ W.delta.range) : W.Crossed y := by
  obtain ⟨v,rfl⟩ := hy
  refine ⟨?_, fun g k => ?_⟩
  · exact (slice_continuous (fun g v => W.op g v) W.op_continuous v).sub continuous_const
  · rw [delta_apply, delta_apply, delta_apply, op_mul, map_sub]
    abel

private def Paired (U : Rep M h G w) : Prop :=
  ∀ g x y, W.op g x ⬝ᵥ U.op g y = LocalTate.χ g.val • (x ⬝ᵥ y)

omit [NeZero h] in
private lemma delta_cup (U : Rep M h G w) (pair : W.Paired U)
    (x) (hx : LocalTate.Crossed (fun g v => W.op g v) x)
    (y) (hy : y ∈ U.delta.range) : U.Cup x y := by
  obtain ⟨v,rfl⟩ := hy
  refine ⟨fun g => -(x g ⬝ᵥ U.op g v),
    (hx.continuous.dotProduct (slice_continuous (fun g v => U.op g v) U.op_continuous v)).neg,
    fun g k => ?_⟩
  dsimp only
  rw [smul_neg, ← pair, hx.mul, op_mul, add_dotProduct, delta_apply, map_sub, dotProduct_sub]
  abel

private lemma high_local (hu : W.Unram) (hd : 0 < d)
    (L : Period M h d) (hc : Compat L) (all : L.Active = Finset.univ)
    (U : Rep M h G w) (pair : (W.plus L).Paired U)
    (dim : finrank ℚ_[p] U.fixed = finrank ℚ_[p] (W.allowed d))
    (bound : Bound (W.plus L) U) :
    W.Goal l d := by
  refine W.close l L U hu hd hc bound U.delta.range U.delta_crossed
    (fun x hx => delta_cup _ _ pair x (W.plus_crossed L _ hx)) ?_
  intro _
  rw [target, all, Finset.card_univ, ZMod.card, add_assoc _ (finrank _ _), ← dim,
      add_comm (finrank _ _) (finrank _ _), U.dim_delta]
  apply le_of_eq
  ring

private lemma unit_pair : (W.plus (T M h)).Paired W.dual := by
  intro g x y
  rw [cyclo_op, smul_dotProduct, dual_dot]
  rfl

private lemma high_pair (L : Period M h d) (S : Period M h (d-h))
    (prod : (T M h).τ * S.τ = L.τ) :
    (W.plus L).Paired (W.plus S).dual := by
  intro g x y
  rw [← (W.plus S).unit_pair, plus_op, plus_op, plus_op, ← mul_smul, alpha_prod prod]

private lemma unit_case [LocalTate.Residual] (hu : W.Unram) (hd : (0 : ℤ) < h) :
    W.Goal l h := by
  obtain ⟨H,i,b⟩ := shrink_bound (W.plus (T M h)) W.dual
  rw [res_plus, res_dual] at b
  refine W.shrink l hu hd H i (high_local _ l (hu.res i _) hd _ (fun _ => rfl)
    T_active _ (unit_pair _) ?_ b)
  rw [allowed, ite_eq_left rfl]
  exact dual_fixed _ (hu.res i _)

private lemma high_case [LocalTate.Residual] (hu : W.Unram) (hd : 0 < d) (gt : (h : ℤ) < d) :
    W.Goal l d := by
  obtain ⟨L,S,prod,all⟩ := high M h gt
  obtain ⟨H,i,b⟩ := shrink_bound (W.plus L) (W.plus S).dual
  rw [res_plus, res_dual, res_plus] at b
  refine W.shrink l hu hd H i (high_local _ l (hu.res i _) hd L
    (fun e => (gt.ne' e).elim) all _ (high_pair _ L S prod) ?_ b)
  rw [allowed, ite_eq_right gt.ne', finrank_bot]
  exact dual_plus_dim _ S (sub_ne_zero.mpr gt.ne') (hu.res i _)

private lemma solved_all [LocalTate.Residual] (hu : W.Unram) (hd : 0 < d) : W.Goal l d := by
  rcases lt_trichotomy d (h : ℤ) with lt | rfl | gt
  · exact W.low_case l hu hd lt
  · exact W.unit_case l hu hd
  · exact W.high_case l hu hd gt

omit [NeZero h] in
private lemma jet_of_eval (z : G → X) (i n)
    (he : ∃ b : w → BDPlus p, ∀ g : G,
      (fun j => M.eval (z g j i)) =
        ((W.mat g).map fun a => M.eval (M.incl h a i)) *ᵥ
          (fun j => BDPlus.act g.val (b j)) - b) :
    W.AtJet i n z := by
  obtain ⟨b,hb⟩ := he
  let f := vec (w:=w) (BPos.proj (p:=p) (R:=integers ℂ_[p]) n)
  refine ⟨f b, fun g => ?_⟩
  have hv : f (fun j => BDPlus.act g.val (b j)) =
      vec (BT.act g.val).toAlgHom (f b) := funext fun j => Jet.proj_act n _ (b j)
  change f (fun j => M.eval (z g j i)) = _
  rw [hb, map_sub]
  unfold f at hv ⊢
  rw [vec_mul, hv, actJ_apply]
  rfl

end Rep

public theorem Theorem.assemblyStep [LocalTate.Residual] : Theorem := by
  intro p _ M h _ G fixes w _ _ A ca hu κ ℓ ck _ transform outside d hd z cz sect mul eval
  let W : Rep M h G.toSubgroup w := ⟨A, ca, fixes, G.isOpen⟩
  let l : Log p := {
    κ := fun g => κ g
    ℓ := ℓ
    cont := continuous_subtype_val.comp ck
    transform := fun g => by
      rw [transform, Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p]]
      rfl
    outside := outside }
  have jets (i n) := W.jet_of_eval z i n (eval i)
  have good : W.Good d z := ⟨cz, mul, sect, fun i => jets i _⟩
  obtain ⟨x,v,hx,hv,h0,eq⟩ := (W.mem_solved ..).mp (W.solved_all l hu hd z good jets)
  exact ⟨x,v,hx,hv,h0,eq⟩

end OAI.NumberTheory.Transcendence.FF.H1
