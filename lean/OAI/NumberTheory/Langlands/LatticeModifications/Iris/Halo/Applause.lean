module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Harvest
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators

/-!
# Final estimates

Combine slot returns along the aperture by telescoping tallies. Clip
both ends in each slot; then approach full mass by continuity. Split the
mask into pieces to use clean ray estimates there; the pulse choice itself
did not have to depend on a choice of those pieces.
-/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology

variable {I : Type} {d : Desk I}

set_option linter.unusedSectionVars false

namespace Play

variable {Z M : Type} [GeneralizedBooleanAlgebra M] {g : Country Z M} {l : LiftSeed Z M d}
variable [Rich l.V] [Rich l.Y] [Rich l.Ym]
variable (e : Play g l)
variable {P : M → (l.V*l.Y).Cut} {Ω : M} {H D : ℝ}

theorem Yield.zero {a b} (ha : 0 ≤ a) (hb : a ≤ b) : e.Yield P Ω D H a b 0 := by
  filter_upwards [e.deep (eventually_ge_atTop 0)] with N n ε he
  refine .of_forall fun π F _ hf G => ?_
  rw [zero_smul]
  refine add_nonneg (Finset.sum_nonneg ?_) ((map_zero _).symm.trans_le (Bud.mono_bill he.le))
  intro c _
  exact sub_nonneg.mpr (lower_toll (e.shorter P F G N ha hb n c) _)

theorem Yield.add {a b c s t} (h : e.Yield P Ω D H a b s)
    (k : e.Yield P Ω D H b c t) : e.Yield P Ω D H a c (s+t) := by
  filter_upwards [h,k] with N i j ε he
  filter_upwards [i _ (half_pos he),j _ (half_pos he)] with π u v F _ hf G
  rw [add_smul]
  apply (add_le_add (u F hf G) (v F hf G)).trans
  rw [add_add_add_comm,←Finset.sum_add_distrib,←map_add,add_halves]
  exact add_le_add (Finset.sum_le_sum fun _ _ => le_of_eq (by abel)) le_rfl

def span (g : Country Z M) (Ω : M) (H a b : ℝ) :=
  (1-H)*(g.mass Ω b - g.mass Ω a)

def depth (l : LiftSeed Z M d) (H : ℝ) := l.W - 4*H

include e in
theorem mass_mono {a b} (ha : 0 ≤ a) (hb : a ≤ b) : g.mass Ω a ≤ g.mass Ω b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hb _)
    (mul_nonneg e.sun.factor_pos.le (e.sun.area_nn _))

section

variable [SemiRotorKit.{0,0}]
variable (hP : Cirquee g l P) (hH : 0 < H) (tiny : H < 1)
    (hd : 0 ≤ depth l H) (hok : g.spoil Ω H)
include hP hH tiny hd hok

theorem short {a b} (ha : 0 < a) (hab : a < b) (hb : b ≤ l.a)
    (width : (b-a)*l.T ≤ H) :
    e.Yield P Ω (depth l H) H a b (span g Ω H a b) := by
  rcases (e.mass_mono (Ω := Ω) ha.le hab.le).eq_or_lt with k|k
  · rw [span,k,sub_self,mul_zero]; exact .zero e ha.le hab.le
  have pos : 0 < span g Ω H a b := mul_pos (sub_pos.mpr tiny) (sub_pos.mpr k)
  have less : span g Ω H a b < g.mass Ω b - g.mass Ω a :=
    mul_lt_of_lt_one_left (sub_pos.mpr k) (sub_lt_self _ hH)
  have cont : Continuous (fun u => g.mass Ω u - g.mass Ω a) := by
    unfold Country.mass; fun_prop
  have near := ((cont.tendsto b).eventually (eventually_gt_nhds less)).and
    (eventually_gt_nhds hab)
  have small : ∀ᶠ u in 𝓝[<] b, u < b := self_mem_nhdsWithin
  obtain ⟨u,hu,gap,au⟩ := (small.and (near.filter_mono nhdsWithin_le_nhds)).exists
  have room := mul_le_mul_of_nonneg_left (hu.le.trans hb) e.sun.K_pos.le
  obtain ⟨R,shine⟩ := e.sun.rays hH.le hok ha au e.ready.root.pos
    (room.trans e.valid.v_room) (room.trans e.valid.y_room) pos gap hH
  exact Strip.yield (e := e)
    ⟨Ω,_,H,depth l H,a,u,b,R,shine,pos,hH,hd,ha,hu,hb, by unfold depth; linarith only [width]⟩ hP

theorem all_slots {a b} (ha : 0 < a) (hab : a < b) (hb : b ≤ l.a) :
    e.Yield P Ω (depth l H) H a b (span g Ω H a b) := by
  let z := H/l.T
  have hp : 0 < z := div_pos hH e.valid.T_pos
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/z)
  rw [div_lt_iff₀ hp] at hn
  induction n generalizing a with
  | zero => rw [Nat.cast_zero,zero_mul] at hn; linarith only [hn,hab]
  | succ n ih =>
    rcases le_or_gt (b-a) z with w|w
    · exact e.short hP hH tiny hd hok ha hab hb ((le_div_iff₀ e.valid.T_pos).mp w)
    have m : a+z < b := by linarith only [w]
    rw [show span g Ω H a b = span g Ω H a (a+z) + span g Ω H (a+z) b by
      unfold span; ring]
    apply Yield.add e
    · exact e.short hP hH tiny hd hok ha (lt_add_of_pos_right _ hp) (m.le.trans hb)
        ((le_div_iff₀ e.valid.T_pos).mp (by rw [add_sub_cancel_left]))
    · rw [Nat.cast_succ] at hn
      exact ih (add_pos ha hp) m (by linarith only [hn])

end

open Classical

private theorem rest {b : M} (h : b ≤ Ω) :
    Tendsto (fun π : Finpartition Ω => π.restrict h) atBot atBot := by
  rw [tendsto_atBot]
  intro σ
  filter_upwards [eventually_le_atBot (σ.extendOfLE h)] with π hπ
  intro x hx
  rw [Finpartition.restrict] at hx
  obtain ⟨ne,inpost⟩ := Finset.mem_erase.mp hx
  obtain ⟨x,hy,rfl⟩ := Finset.mem_image.mp inpost
  obtain ⟨c,hc,k⟩ := hπ hy
  rcases σ.mem_parts_or_eq_sdiff_of_mem_extendOfLE _ hc with i | rfl
  · exact ⟨c,i,inf_le_of_left_le k⟩
  exact (ne (le_sdiff.mp k).2.eq_bot).elim

private theorem reassemble {σ π : Finpartition Ω} (h : π ≤ σ)
    (f : M → Bud d.U) :
    ∑ c : σ.parts, ∑ x ∈ (π.restrict (σ.le c.property)).parts, f x =
    ∑ x ∈ π.parts, f x := by
  let g (x) := if x = ⊥ then 0 else f x
  have g0 : g ⊥ = 0 := ite_eq_left rfl
  have step (c : σ.parts) :
      ∑ x ∈ (π.restrict (σ.le c.property)).parts, f x =
      ∑ x ∈ π.parts, g (x ⊓ c.val) := by
    rw [←π.sum_restrict (σ.le c.property) g g0]
    exact Finset.sum_congr rfl fun _ hx => (ite_eq_right (Finpartition.ne_bot _ hx)).symm
  simp_rw [step]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨b,hb,hxb⟩ := h hx
  rw [Finset.sum_eq_single_of_mem (⟨b,hb⟩ : σ.parts) (Finset.mem_univ _)]
  · rw [inf_eq_left.mpr hxb]; exact ite_eq_right (π.ne_bot hx)
  · intro c _ hne
    rw [show x ⊓ c.val = ⊥ from ((σ.disjoint hb c.property (fun he => hne (Subtype.ext he.symm))).mono_left hxb).eq_bot,g0]

include e in
private theorem sum_span (σ : Finpartition Ω) (H a b : ℝ) :
    ∑ c : σ.parts, span g c.val H a b = span g Ω H a b := by
  refine (Finset.sum_attach σ.parts (fun c => span g c H a b)).trans ?_
  simp only [span,Country.mass,←Finset.mul_sum, Finset.sum_sub_distrib, ←Finset.sum_mul,
    e.sun.area_add.sum_parts]

variable [SemiRotorKit.{0,0}]

theorem aperture (hP : Cirquee g l P) (hH : 0 < H) (tiny : H < 1)
    (hd : 0 ≤ depth l H)
    {a b} (ha : 0 < a) (hab : a < b) (hb : b ≤ l.a) :
    e.Yield P Ω (depth l H) H a b (span g Ω H a b) := by
  obtain ⟨σ,clean⟩ := ((Mask.eventually_bits Ω).mp
    (Mask.eventually_tiny.mp (e.sun.spoil_eventually H hH) Ω)).exists
  filter_upwards [eventually_all.mpr (fun c : σ.parts =>
    e.all_slots hP hH tiny hd (clean c c.property) ha hab hb)] with N near ε he
  obtain ⟨δ,dpos,k⟩ := crumb (Finset.univ (α := ↥σ.parts)) he
  filter_upwards [eventually_le_atBot σ, eventually_all.mpr (fun c : σ.parts =>
    (rest (σ.le c.property)).eventually (near c δ dpos))] with π fine works F _ hf G
  have h := Finset.sum_le_sum (s := Finset.univ) (fun c _ => works c F hf G)
  rw [←Finset.sum_smul, sum_span e, Finset.sum_add_distrib, reassemble fine, ←map_sum] at h
  exact h.trans (add_le_add le_rfl (Bud.mono_bill k))

theorem scale (Ω : M) (hP : Cirquee g l P) : e.ScaleGoal P Ω := by
  intro ε he
  let mass H := span g Ω H H l.a
  let S := g.mass Ω l.a
  let val (H : ℝ) := mass H * (depth l H * e.net H)
  have cont : Continuous val := by
    unfold val mass span Country.mass depth net
    fun_prop
  have zero : val 0 = S * (l.W * g.gross e.x) := by
    simp [val,S,mass,span,Country.mass,depth,net,e.sun.dim_pos.ne']
  have pos : ∀ᶠ H : ℝ in 𝓝[>] 0, 0 < H := self_mem_nhdsWithin
  obtain ⟨H,h,i,j,k,v⟩ := (pos.and ((eventually_lt_nhds e.valid.a_pos |>.and
    ((eventually_lt_nhds zero_lt_one).and
      ((eventually_lt_nhds (show 0 < l.W/4 by linarith only [e.valid.W_pos])).and
        ((cont.tendsto 0).eventually
          (eventually_gt_nhds (sub_lt_self (val 0) (half_pos he))))))).filter_mono
      nhdsWithin_le_nhds)).exists
  have le : mass H ≤ S := by
    apply le_trans (mul_le_of_le_one_left (sub_nonneg.mpr (e.mass_mono h.le i.le))
      (sub_le_self _ h.le))
    exact sub_le_self _ (mul_nonneg (mul_nonneg e.sun.factor_pos.le (e.sun.area_nn Ω))
      (pow_nonneg h.le _))
  obtain ⟨N,n⟩ := (e.aperture (Ω := Ω) hP h j
    (by unfold depth; linarith only [k]) h i le_rfl).exists
  filter_upwards [n _ (half_pos he)] with π win F _ hf G
  specialize win F hf G
  rw [smul_sub,Bud.smul_bill,sub_le_iff_le_add',←add_assoc,←sub_le_iff_le_add,
    ←map_sub] at win
  rw [zero] at v
  have w : S * (l.W * g.gross e.x) - ε ≤ val H - ε/2 := by linarith only [v]
  apply (Bud.mono_bill w).trans (win.trans _)
  refine add_le_add (smul_le_smul_of_nonneg_right le (nonneg ..))
    (Finset.sum_le_sum fun c _ => ?_)
  exact (sub_le_self _ (positive ..)).trans (lower_toll inf_le_left _)

end Play

theorem lift_pulse {Z M : Type} [GeneralizedBooleanAlgebra M] [SemiRotorKit.{0,0}]
    (hd : d.Open) {g : Country Z M} {K : ℝ} (hg : g.Sunny K)
    (l : LiftSeed Z M d) (hl : l.Valid g K)
    (Ω : M) (S : ℝ) (hS : 0 < S) (h : g.mass Ω l.a ≤ S) :
    ∃ p, Lifts g l Ω S p := by
  have := rich_of _ hd hl.v
  have := rich_of _ hd hl.y.weighs
  have := rich_of _ hd hl.ym
  exact objective hd hg hl Ω S hS h (fun _ hP e => e.scale Ω hP)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
