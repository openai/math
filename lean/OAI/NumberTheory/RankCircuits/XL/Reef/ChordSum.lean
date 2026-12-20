module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Miller
public import OAI.NumberTheory.RankCircuits.XL.Reef.Island

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {q : Nat.Primes} (D : WeierstrassCurve (ZMod q.val))
  (K : Type*) [Field K] [CharP K q.val]

namespace Island

open Miller
variable {D K}
local notation "G" => Pt (island D K)
local notation "F" => fr D K

private def beacon (T W : G) : RingOf (island D K) :=
  xc W ^ q.val * yc T - xc T * yc W ^ q.val

private lemma wt_beacon (T W : G) :
    wt (beacon T W) = ((2 + q.val * 3 : ℕ) : WithBot ℕ) := by
  have hx (P : G) : wt (xc P) = 2 := wt_X _
  have hy (P : G) : wt (yc P) = 3 :=
    wt_Y (Polynomial.degree_C_le.trans (by decide))
  have hh : q.val * 2 + 3 < 2 + q.val * 3 := by have := q.prop.one_lt; omega
  rw [beacon,wt_sub_right]
  · rw [wt_mul,wt_pow,hx,hy]
    rw [Nat.cast_add,Nat.cast_mul,nsmul_eq_mul]
    rfl
  rw [wt_mul,wt_mul,wt_pow,wt_pow,hx,hx,hy,hy]
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,nsmul_eq_mul] using
    (show ((q.val * 2 + 3 : ℕ) : WithBot ℕ) < ((2 + q.val * 3 : ℕ) : WithBot ℕ)
      from WithBot.coe_lt_coe.mpr hh)

private lemma high (T W : G) : beacon T W ∈ mark W ^ q.val :=
  (mark W ^ q.val).sub_mem
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (xc_mem W) _))
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (yc_mem W) _))

private lemma vanish {P T W : G} (he : F W = T)
    (heq : ((F P).x - T.x)*(P.y - T.y) = (P.x - T.x)*((F P).y - T.y)) :
    beacon T W ∈ mark P := by
  let e := Ideal.Quotient.mk (mark P)
  let f := e.comp (konst (island D K))
  have x (Q : G) : e (xc Q) = f (P.x - Q.x) := by
    have hz : e (xc P) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (xc_mem P)
    rw [← sub_zero (e (xc Q)), ← hz, ← map_sub, xc_sub]
    rfl
  have y (Q : G) : e (yc Q) = f (P.y - Q.y) := by
    have hz : e (yc P) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (yc_mem P)
    rw [← sub_zero (e (yc Q)), ← hz, ← map_sub, yc_sub]
    rfl
  rw [← he,x_fr,y_fr,x_fr,y_fr] at heq
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change e (beacon T W) = 0
  rw [beacon,map_sub,map_mul,map_mul,map_pow,map_pow,x,x,y,y,
    ← map_pow,← map_pow,← map_mul,← map_mul,
    ← he,x_fr,y_fr,sub_pow_char,sub_pow_char,heq,sub_self]

private lemma aligned {P T W : G} (he : F W = T) (ht : T ≠ 0)
    (hp : P ≠ 0) (ha : P + F P + T = 0) : beacon T W ∈ mark P := by
  apply vanish he
  have h : -(T+P) = F P := by rw [neg_eq_iff_add_eq_zero,add_assoc,add_comm T]; exact ha
  obtain ⟨m,c⟩ := Pt.exists_chord ht hp
    (neg_ne_zero.mp (by rw [h]; exact (fr_eq_zero P).not.mpr hp))
  rw [← c.symm.through,← h,Pt.x_neg,c.third,add_sub_cancel_right]
  ring

private lemma sum_neg (s : Finset G) (h : ∀ P ∈ s, -P ∈ s) : (2 : ℕ) • ∑ P ∈ s, P = 0 := by
  rw [two_smul,add_eq_zero_iff_eq_neg,← Finset.sum_neg_distrib]
  exact Finset.sum_bij' (fun P _ => -P) (fun P _ => -P) h h
    (fun P _ => neg_neg P) (fun P _ => neg_neg P) (fun P _ => (neg_neg P).symm)

variable (D K) in
private lemma first_batch :
    ∃ S : Multiset G, S.Nodup ∧ S.card + 1 = (plus D K).ncard ∧
      (∀ P ∈ S, P ≠ 0 ∧ F P = P) ∧ (2 : ℕ) • S.sum = 0 := by
  classical
  let s := (plus_finite D K).toFinset
  have mem (P) : P ∈ s ↔ F P = P := Set.Finite.mem_toFinset _
  have hz : 0 ∈ s := (mem 0).mpr (map_zero _)
  refine ⟨(s.erase 0).val, (s.erase 0).nodup, ?_, ?_, ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ (plus_finite D K)]
    exact Finset.card_erase_add_one hz
  · intro P hp
    obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hp
    exact ⟨hne,(mem P).mp hp⟩
  · rw [Finset.sum_val,Finset.sum_erase_eq_sub hz,id_eq,sub_zero]
    exact sum_neg s (fun P hp => (mem _).mpr (by rw [map_neg,(mem _).mp hp]))

variable [D.IsElliptic] [IsAlgClosed K]

private lemma second_batch {T V : G} (hV : V + F V + T = 0) :
    ∃ S : Multiset G, S.Nodup ∧ S.card = (minus D K).ncard ∧
      (∀ P ∈ S, P + F P + T = 0) ∧ (2 : ℕ) • S.sum = (2 : ℕ) • ((minus D K).ncard • V) := by
  let s := (minus_finite D K).toFinset
  have mem (P) : P ∈ s ↔ F P = -P := Set.Finite.mem_toFinset _
  rw [Set.ncard_eq_toFinset_card _ (minus_finite D K)]
  refine ⟨s.val.map (V + ·), s.nodup.map (fun _ _ => add_left_cancel),
    Multiset.card_map .., ?_, ?_⟩
  · intro P hp
    obtain ⟨Q,hq,rfl⟩ := Multiset.mem_map.mp hp
    rw [map_add,(mem Q).mp hq,add_add_add_comm,add_neg_cancel,add_zero,hV]
  · change (2 : ℕ) • (∑ P ∈ s, (V + P)) = (2 : ℕ) • (s.card • V)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_add, sum_neg, add_zero]
    exact fun P hp => (mem _).mpr (by rw [map_neg,(mem _).mp hp])

private lemma weighted_sum {T V W : G} (hV : V + F V + T = 0) (hW : F W = T)
    (ht : F T ≠ T) (h₁ : T + F T + T ≠ 0) (h₂ : T + F T + F T ≠ 0) :
    (2 : ℕ) • (T + (minus D K).ncard • V + q.val • W) = 0 := by
  have nt : T ≠ 0 := fun e => ht (by rw [e,map_zero])
  have nw : W ≠ 0 := fun e => nt (by rw [← hW,e,map_zero])
  obtain ⟨s,sd,sc,sa,sn⟩ := first_batch D K
  obtain ⟨r,rd,rc,ra,rn⟩ := second_batch hV
  let S := T ::ₘ (s+r)
  have rnz (P) (hp : P ∈ r) : P ≠ 0 := by
    intro hz
    exact nt (by simpa [hz] using ra P hp)
  have sz : 0 ∉ S := by
    intro e
    rcases Multiset.mem_cons.mp e with e | e
    · exact nt e.symm
    rcases Multiset.mem_add.mp e with e | e
    · exact (sa _ e).1 rfl
    · exact rnz _ e rfl
  have nd : S.Nodup := by
    refine Multiset.nodup_cons.mpr ⟨?_,Multiset.nodup_add.mpr
      ⟨sd,rd,Multiset.disjoint_left.mpr ?_⟩⟩
    · intro e
      rcases Multiset.mem_add.mp e with e | e
      · exact ht (sa _ e).2
      · exact h₁ (ra _ e)
    · intro P hp hp'
      have e := ra _ hp'
      rw [(sa _ hp).2] at e
      have e' := congrArg F e
      rw [map_add,map_add,map_zero,(sa _ hp).2] at e'
      exact ht (add_left_cancel (e'.trans e.symm))
  have wo : W ∉ S := by
    intro e
    rcases Multiset.mem_cons.mp e with e | e
    · exact ht ((congrArg F e.symm).trans hW)
    rcases Multiset.mem_add.mp e with e | e
    · have ew := (sa _ e).2
      exact ht (by rw [← hW,ew,ew])
    · have ew := congrArg F (ra _ e)
      rw [map_add,map_add,map_zero,hW] at ew
      exact h₂ ew
  have mem (P) (hp : P ∈ S) : beacon T W ∈ mark P := by
    rcases Multiset.mem_cons.mp hp with rfl | e
    · exact vanish hW (by simp)
    rcases Multiset.mem_add.mp e with e | e
    · exact vanish hW (by rw [(sa _ e).2])
    · exact aligned hW nt (rnz _ e) (ra _ e)
  have card : S.card + q.val = 2 + q.val * 3 := by
    rw [Multiset.card_cons,Multiset.card_add]
    have := card_total D K
    omega
  have e := squeeze sz nd nw wo mem (high T W) (by rw [card,wt_beacon])
  rw [Multiset.sum_cons,Multiset.sum_add] at e
  have e' := congrArg ((2 : ℕ) • ·) e
  rw [smul_add,smul_add,smul_add,sn,zero_add,rn,smul_zero] at e'
  rw [smul_add,smul_add,e']

/-- A pointwise characteristic equation with mild nondegeneracy
conditions, doubled to ignore 2-torsion. -/
theorem characteristic (U T : G) (hT : T = F U + F (F U))
    (ht : F T ≠ T) (h₁ : T + F T + T ≠ 0) (h₂ : T + F T + F T ≠ 0) :
    (2 : ℕ) • (F (F U) - (echo D) • F U + q.val • U) = 0 := by
  have h := weighted_sum (V := -F U) (W := U + F U)
    (by rw [map_neg,hT]; abel) (by rw [map_add,hT]) ht h₁ h₂
  rw [hT,smul_add q.val, smul_neg, ← natCast_zsmul (F U) (minus D K).ncard,
    card_minus,add_smul,add_smul,one_smul, natCast_zsmul] at h
  rw [← h]
  congr 1
  abel

end Island
end OAI.NumberTheory.RankCircuits.XL.Reef
