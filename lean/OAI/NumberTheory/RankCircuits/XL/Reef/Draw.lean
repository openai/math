module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Prize
public import OAI.NumberTheory.RankCircuits.XL.Reef.Reduction
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
namespace Jet

variable {p : Nat.Primes} {k : ℕ}

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {W : GRep p}
variable {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
variable [Geometry] (i : QB →+* L) (r : Realization E W)

variable {K : Type} [Field K] [CharZero K] (j : QB →+* K) (d : Lagoon L K)

omit [IsAlgClosed L] in
private lemma x_separates (P : Harbor E L) (hd : ∀ z, d.Res (i z) (j z)) (p : Nat.Primes) (k : ℕ) :
    ∃ (A : Harbor E QB) (u : Fleet p k P → K), Function.Injective u ∧
      ∀ Q, d.Res (Q.val + Pt.act i A).x (u Q) := by
  have cc := Lagoon.Coast.of_map (spread E QB) i j hd
  rw [spread_map,spread_map] at cc
  have hc (A : Harbor E QB) : cc.reduce (Pt.act i A) = Pt.act j A := by
    by_cases h : A = 0
    · simp [h]
    refine (cc.spec_reduce _).unique (.inr ⟨by simpa,by simpa,?_,?_⟩)
    · simp [hd]
    · simp [hd]
  -- Translate by A so reductions of divided points become separated by x.
  obtain ⟨B,hB⟩ : ∃ B : Harbor E QB, cc.reduce P + cc.reduce P + Pt.act j B ≠ 0 := by
    by_contra! h
    have he (B) : Pt.act j B = Pt.act j 0 :=
      add_left_cancel ((h B).trans (h 0).symm)
    have := (Geometry.fibrous (spread E QB)).infinite
    obtain ⟨B,hB⟩ := exists_ne (0 : Harbor E QB)
    exact hB (Pt.act_injective j (he B))
  obtain ⟨A,hA⟩ := (Geometry.fibrous _).divide (NeZero.ne (2*p.val^k)) B
  let J (Q : Fleet p k P) := cc.reduce (Q.val + Pt.act i A)
  have hnon (Q R : Fleet p k P) : J Q + J R ≠ 0 := by
    intro he
    replace he := congrArg ((p.val^k : ℕ) • ·) he
    unfold J at he
    rw [smul_zero,map_add,map_add,hc,add_add_add_comm,← two_smul ℕ,
      smul_add,smul_add,← map_nsmul,← map_nsmul cc.reduce,Q.prop,R.prop,
      smul_comm (p.val^k : ℕ) (2 : ℕ),← mul_smul,← map_nsmul,hA] at he
    exact hB he
  have hn (Q) : J Q ≠ 0 := fun he => hnon Q Q (by rw [he,add_zero])
  refine ⟨A,fun Q => (J Q).x,?_, fun Q => ((cc.spec_reduce _).wet (hn Q)).x⟩
  intro Q R hx
  have hqr := ((Pt.x_eq_iff (hn Q) (hn R)).mp hx).resolve_right
    (fun he => hnon Q R (by rw [he,neg_add_cancel]))
  unfold J at hqr
  rw [map_add,map_add,add_left_inj] at hqr
  refine Subtype.ext (sub_eq_zero.mp (by_contradiction fun h => ?_))
  exact cc.reduce_ne (Nat.cast_ne_zero.mpr (NeZero.ne (p.val^k)))
    (by rw [smul_sub,Q.prop,R.prop,sub_self]) h (by rw [map_sub,hqr,sub_self])

omit [Geometry] [CharZero K] in
private lemma draw_exp {T : Type} [Fintype T] {u : T → K} (hu : Function.Injective u)
    (f : T → K) (b : T) (hb : f b ≠ 0) :
    ∃ m : ℕ, ∑ Q, f Q * u Q ^ m ≠ 0 := by
  by_contra! h
  let e := (Fintype.equivFin T).symm
  have hc : f ∘ e = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hu.comp e.injective)
    (fun m => (e.sum_comp (fun t => f t * u t ^ (m : ℕ))).trans (h m))
  exact hb (by simpa using congrFun hc (e.symm b))

lemma draw (P : Harbor E L) (k) (v : Lane p) (hd : ∀ z, d.Res (i z) (j z)) :
    ∃ U a, Prize i r P k v U ∧ d.Res U a ∧ a ≠ 0 := by
  have : Finite (Fleet p k P) := (Geometry.fibrous _).finite (NeZero.ne _) _
  let := Fintype.ofFinite (Fleet p k P)
  obtain ⟨A,u,hu,hx⟩ := x_separates i j d P hd p k
  obtain ⟨B⟩ := fleet_nonempty p k P
  choose z hz using gap i r B
  let f Q := token k v (z Q)
  obtain ⟨m,hm⟩ := draw_exp hu (fun Q => j (f Q)) B ((map_ne_zero _).mpr (token_ne _ _ _))
  let U := ∑ Q, i (f Q) * (Q.val + Pt.act i A).x ^ m
  have hU : d.Res U (∑ Q, j (f Q) * u Q ^ m) :=
    Lagoon.Res.sum (fun Q _ => (hd _).mul ((hx Q).pow m))
  refine ⟨U,_,⟨hU.ne hm,fun σ hσ hp w hw => ?_⟩,hU,hm⟩
  let s : Fleet p k P → Fleet p k P := fun Q =>
    ⟨Pt.act σ Q.val, by rw [← map_nsmul,Q.prop,hp]⟩
  have hs : Function.Bijective s := Finite.injective_iff_bijective.mp
    (fun _ _ e => Subtype.ext (Pt.act_injective σ (congrArg Subtype.val e)))
  have hA : Pt.act σ (Pt.act i A) = Pt.act i A := by
    rw [Pt.act_act, show σ.comp i = i from RingHom.ext hσ]
  dsimp only [U]
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_bijective s hs _ _ (fun Q => ?_)
  have he : mask p k (z Q) = mask p k (w + z (s Q)) := by
    rw [← (lines i r).node_eq, map_add,hz,hz,← hw.apply hσ Q]
    dsimp [s]
    abel
  have hf : f Q = token k v w * f (s Q) := (token_congr he).trans (token_add ..)
  rw [map_mul,map_pow,hσ,hf,map_mul,mul_assoc,← Pt.x_act,map_add,hA]

lemma prize_exists (P : Harbor E L) (k) (v : Lane p) : ∃ U, Prize i r P k v U := by
  let d : Lagoon L L := {
    Res := Eq
    unique' := fun e e' => e.symm.trans e'
    one := rfl
    sub' := fun e e' => by rw [e,e']
    mul' := fun e e' => by rw [e,e']
    huge_inv := fun h => (h ⟨_,rfl⟩).elim
  }
  obtain ⟨U,_,h,_⟩ := draw i r i d P k v (fun _ => rfl)
  exact ⟨U,h⟩
