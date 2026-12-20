module
public import OAI.NumberTheory.RankCircuits.EC.Prepare
public import OAI.NumberTheory.RankCircuits.EC.Metric

/-!
# Heights of primed seeds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Steps Model

variable {r : ℕ} {S : Shoots r} {bad : Finset Nat.Primes}

namespace Shoots

def gen (S : Shoots r) : Fin r ⊕ Bool → Z
  | .inl i => S.lift (step i)
  | .inr false => Z.mk 1 0
  | .inr true => Z.mk 0 1

lemma mem_lift (S : Shoots r) (x) :
    S.lift x ∈ AddSubgroup.closure (Set.range (fun i => S.lift (step i))) := by
  induction x using Steps.induction with
  | basis i => exact AddSubgroup.subset_closure (Set.mem_range_self i)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg _ hx => rw [map_neg]; exact neg_mem hx

lemma generates (S : Shoots r) :
    AddSubgroup.closure (Set.range S.gen) = S.point.range.comap pr := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le,Set.range_subset_iff]
    rintro (i|(_|_))
    · exact ⟨step i,rfl⟩
    · exact ⟨0,by simpa [gen] using (period 1 0).symm⟩
    · exact ⟨0,by simpa [gen] using (period 0 1).symm⟩
  · rintro z ⟨x,hx⟩
    obtain ⟨i,j,h⟩ := (pr_eq_zero_iff (z-S.lift x)).mp (by rw [map_sub,S.pr_lift,hx,sub_self])
    have k : Z.mk i j = i • S.gen (.inr false) + j • S.gen (.inr true) := by
      ext <;> simp [gen]
    rw [sub_eq_iff_eq_add.mp h,k]
    exact add_mem (add_mem (zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self _)) _)
      (zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self _)) _))
      (AddSubgroup.closure_mono (k := Set.range S.gen) (Set.range_subset_iff.mpr fun l => ⟨.inl l,rfl⟩) (S.mem_lift x))

end Shoots

namespace Model.Primed

variable {E : Model} (H : E.Primed S bad)
include H

lemma bar_ok (z) (hz : pr z ∈ S.point.range) : pr (bar z) = 0 := by
  obtain ⟨x,hx⟩ := hz
  have hp : pr (z-S.lift x) = 0 := by rw [map_sub,S.pr_lift,hx,sub_self]
  rw [← sub_add_cancel z (S.lift x),map_add,map_add,bar_period hp,hp,H.flat,zero_add]

lemma lead_lift (g : Aut.G) (x) :
    g (E.T.lead (S.lift x)) = E.T.lead (S.lift x) := by
  have aux y (hy : Key y) :
      g (E.T.lead (S.lift y)) = E.T.lead (S.lift y) := by
    rw [E.T.lead_of_ne (H.point_ne hy),H.fixed _ hy]
  refine E.lead_fixed ?_ ?_ ?_ (S.mem_lift x)
  · exact fun _ => H.rat _ g
  · exact fun _ => aux _ (.one _)
  · intro i j ne
    simpa using aux _ (.pair i j ne)

lemma all_fixed (g : Aut.G) (z) (hz : pr z ∈ S.point.range) :
    g (E.T.lead z) = E.T.lead z := by
  obtain ⟨x,hx⟩ := hz
  have sq := lead_sq_congr E.T (H.flat x) (w:=z) hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq.symm with he|he <;>
    simp [he,H.lead_lift]

lemma sigma_fixed (g : Aut.G) (x) :
    g (E.T.sigma (S.lift x)) = E.T.sigma (S.lift x) := by
  rcases eq_or_ne (pr (S.lift x)) 0 with h|h
  · rw [(E.T.sigma_eq_zero _).mpr h,map_zero]
  rw [← E.T.lead_of_ne h,H.lead_lift]

end Model.Primed

namespace Geo

structure Planted (E : Geo) (S : Shoots r) (bad : Finset Nat.Primes) : Prop
    extends E.toModel.Primed S bad where
  good : ∀ p, p ∉ bad → E.Good p

namespace Planted

variable {E : Geo} (H : E.Planted S bad)
include H

lemma delta_fin (p) (e : ℂ ≃+* Cp p) (x) :
    E.delta (.fin e) (S.point x) = E.rho (.fin e) (S.point x) := by
  by_cases hp : p ∈ bad
  · exact E.delta_small _ (H.small p hp e x)
  exact E.delta_good e (H.good p hp) _

lemma log_fin (p) (e : ℂ ≃+* Cp p) (x) :
    E.logN (.fin e) (S.point x) = 0 := by
  have aux y (hy : Key y) : E.logN (.fin e) (S.point y) = 0 := by
    have pos := E.delta_pos (.fin e) (H.point_ne hy)
    have eq := H.norm y hy p e
    rw [S.pr_lift] at pos
    rw [E.metric,S.pr_lift,← H.delta_fin] at eq
    mist only [pos,eq]
  exact ((E.quad _).comp S.point).vanishes
    (fun _ => aux _ (.one _)) (fun _ _ ne => aux _ (.pair _ _ ne)) x

lemma log_arch (g k : Aut.G) (x) :
    E.logN (.inf g) (S.point x) ≤ E.logN (.inf k) (S.point x) := by
  let C := (E.slack (.inf g)) * E.slack (.inf k)
  have bd y : Real.exp (E.logN (.inf g) (S.point y) - E.logN (.inf k) (S.point y)) ≤ C := by
    unfold C
    rcases eq_or_ne (S.point y) 0 with h|h
    · rw [h, logN_zero, logN_zero]; mist only
    have eq : (World.inf g).v (E.T.sigma (S.lift y)) =
        (World.inf k).v (E.T.sigma (S.lift y)) := by
      rw [World.v_inf,World.v_inf,H.sigma_fixed,H.sigma_fixed]
    rw [E.metric,E.metric,S.pr_lift] at eq
    have dist : E.rho (.inf g) (S.point y) = E.rho (.inf k) (S.point y) := by
      rw [rho_inf,rho_inf,H.rat y g,H.rat y k]
    mist only [eq,h,dist]
  by_contra! lt
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.log C /
    (E.logN (.inf g) (S.point x) - E.logN (.inf k) (S.point x)))
  have sq : (n:ℝ) ≤ n^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  have b := Real.log_le_log (Real.exp_pos _) (bd (n • x))
  rw [Real.log_exp,map_nsmul,logN_nsmul,logN_nsmul,← mul_sub] at b
  exact not_lt_of_ge b ((div_lt_iff₀ (sub_pos.mpr lt)).mp (hn.trans_le sq))

lemma northcott (C : ℝ) : {x | E.logN (.inf 1) (S.point x) ≤ C}.Finite := by
  let s x := E.T.sigma (S.lift x)
  let X x := s x ^ 2 * E.T.x (S.point x)
  let Y x := s x ^ 3 * E.T.y (S.point x)
  let f x := (s x, X x, Y x)
  have zero x : s x = 0 ↔ S.point x = 0 := E.T.sigma_eq_zero _
  have inj : Function.Injective f := by
    intro x y h
    simp only [f,X,Y,Prod.mk.injEq] at h
    obtain ⟨hs,hx,hy⟩ := h
    have eq : S.point x = 0 ↔ S.point y = 0 := by rw [← zero,← zero,hs]
    apply H.inj
    by_cases hz : s y = 0
    · rw [zero] at hz; rw [eq.mpr hz,hz]
    rw [hs] at hx hy
    exact E.curve.ext eq (mul_left_cancel₀ (pow_ne_zero _ hz) hx)
      (mul_left_cancel₀ (pow_ne_zero _ hz) hy)
  let B := E.slack (.inf 1) ^ 5 * Real.exp (3 * max C 0)
  have fin := finite_boundedRats B
  refine Set.Finite.of_finite_image ((fin.prod (fin.prod fin)).subset ?_) inj.injOn
  rintro _ ⟨x,h,rfl⟩
  change E.logN _ _ ≤ C at h
  have pad (p) (e : ℂ ≃+* Cp p) :
      (World.fin e).v (s x) ≤ 1 ∧ (World.fin e).v (X x) ≤ 1 ∧ (World.fin e).v (Y x) ≤ 1 := by
    unfold X Y
    rcases eq_or_ne (S.point x) 0 with hz|ne
    · simp [(zero x).mpr hz]
    have v : (World.fin e).v (s x) = E.rho (.fin e) (S.point x) := by
      unfold s
      rw [E.metric,S.pr_lift,H.delta_fin,H.log_fin,Real.exp_zero,mul_one]
    mist only [v,E.rho_x (.fin e) ne,E.rho_y (.fin e) ne]
  have arch :
      (World.inf 1).v (s x) ≤ B ∧ (World.inf 1).v (X x) ≤ B ∧ (World.inf 1).v (Y x) ≤ B := by
    unfold X Y s B
    have eq := E.metric (.inf 1) (S.lift x)
    rw [S.pr_lift] at eq
    mist only [eq,E.delta_xy (.inf 1) (S.point x),h,le_max_left C 0,le_max_right C 0]
  refine ⟨⟨fun g => H.sigma_fixed g x,fun p e => (pad p e).1,arch.1⟩,
    ⟨?_,fun p e => (pad p e).2.1,arch.2.1⟩,⟨?_,fun p e => (pad p e).2.2,arch.2.2⟩⟩
  · intro g
    change g (X x) = X x
    unfold X s
    rw [map_mul,map_pow,H.sigma_fixed,← E.auto_x,H.rat x g]
  · intro g
    change g (Y x) = Y x
    unfold Y s
    rw [map_mul,map_pow,H.sigma_fixed,← E.auto_y,H.rat x g]

lemma vector :
    ∃ v : Pt →+ EuclideanSpace ℝ (Fin r), ∃ C : ℝ,
      (∀ g x, E.logN (.inf g) (S.point x) = ‖v (S.point x)‖ ^ 2) ∧
      ∀ t, ∃ x, dist (v (S.point x)) t ≤ C := by
  obtain ⟨v,C,hv,hC⟩ := ((E.quad (.inf 1)).comp S.point).euclidean H.northcott H.inj
  exact ⟨v,C,fun g x => ((H.log_arch g 1 x).antisymm (H.log_arch 1 g x)).trans (hv x),hC⟩

end Planted
end Geo
end OAI.NumberTheory.RankCircuits.EC
