module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Image

/-!
# Identifying constrained sections

In a pack image, the shadow whole solutions equal the intrinsic
solutions for the lifted history.

Induct on moves. Given equality at the previous stage, there is
a common subspace in both putative next solutions: add the old
shadow sections for the move cut (the "anchor") to shifted old
solutions. This sum's length can be computed using the relative
scalar reflection in the shadow data. Both candidate solutions
have matching affine length at sufficiently large widths; the
anchor profiles have asymptotically correct increments over a fixed
width change, so the common subspace has vanishing deficit.
Both solutions are prefix-closed; therefore they agree at each width.

We use this argument instead of comparing vertical reductions
across the reconstruction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace Pack

variable (P : Pack D)

namespace Image

variable {P} {S : Square D} (I : P.Image S) {X Y : P.Cuts} {T : D.R}

variable {B : P.Hist} {m : Move D.K P.Cuts}

theorem degree_hi (k : P.Valid B) :
    S.tape.deg (B.instCut I.lift) ⊤ = P.degree B P.hi := by
  induction B with
  | nil => simp [P.degree_nil_hi]
  | cons m B ih =>
    rw [History.instCut_cons,S.tape.deg_cons_top,ih k.tail,P.degree_cons_hi k.head.good,
        Move.cost_map,Move.map_X,I.len_lift k.head.good]
    exact (I.small k.head).adm

theorem len_match (k : P.Valid B) :
    ∀ᶠ w in atTop, len (S.tape.sol (B.instCut I.lift) w) = len (I.sect B P.hi w) := by
  filter_upwards [eventually_gt_atTop B.cost] with w hw
  rw [I.count k P.bounded_hi w,k.count_hi hw,S.tape.len_sol,I.degree_hi k]
  rw [History.cost_instCut]; exact hw.le


def common (B : P.Hist) (m : Move D.K P.Cuts) (f : D.R) : S.Sections :=
  fun w => (S.send f (w - m.cost) w).map (I.sect B P.hi (w - m.cost)) ⊔ I.sect B m.X w

variable {f : D.R}

theorem common_le (k : P.Valid (m :: B)) (hf : D.Clears m.v m.d f) :
    I.common B m f ≤ I.sect (m :: B) P.hi :=
  fun w => sup_le (I.clear k hf w) (I.anchor k w)

theorem common_len (k : P.Valid (m :: B)) (hf : D.Clears m.v m.d f) (w) :
    len (I.common B m f w) = P.count B P.hi (w-m.cost) +
      P.count B m.X w - P.count B m.X (w-m.cost) := by
  have g := (S.send f (w - m.cost) w).len_grade
    (I.sect B P.hi (w-m.cost)) (I.sect B m.X w)
  have hw : w-m.cost + f.cost D.n ≤ w :=
    (add_le_add le_rfl hf.cost).trans_eq (sub_add_cancel w m.cost)
  rw [I.reflect k.tail k.head hf.good hf.scalar hf.ne hw,
      I.count k.tail k.head (w-m.cost),I.count k.tail P.bounded_hi,I.count k.tail k.head] at g
  exact eq_sub_of_add_eq' g

theorem common_dist (k : P.Valid (m :: B)) (hf : D.Clears m.v m.d f) :
    Tendsto (fun w => dist (I.common B m f w) (I.sect (m :: B) P.hi w)) atTop (𝓝 0) := by
  have ht : Tendsto (fun w => w-m.cost) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id

  obtain ⟨r,hr⟩ := k.tail.asymptote k.head
  have h := (hr.comp ht).sub hr
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (History.cost (m :: B)),
    ht.eventually (eventually_gt_atTop B.cost)] with w h₁ h₂
  rw [dist_rank_of_le (I.common_le k hf w),I.count k P.bounded_hi,I.common_len k hf,
      k.count_hi h₁,k.tail.count_hi h₂,P.degree_cons_hi k.head.good]
  simp only [Function.comp_apply]
  ring

private theorem le_sec_aux (k : P.Valid B) (hx : P.Bounded X)
    (eq : I.sect B P.hi = S.tape.sol (B.instCut I.lift)) :
    I.sect B X ≤ S.tape.sec (B.instCut I.lift) (I.lift X) :=
  fun w => le_inf (((I.inside k hx).trans_eq eq) w) (I.le_sat k hx w)

theorem common_sol (k : P.Valid (m :: B)) (hf : D.Clears m.v m.d f)
    (eq : I.sect B P.hi = S.tape.sol (B.instCut I.lift)) :
    I.common B m f ≤ S.tape.sol (History.instCut I.lift (m :: B)) := by
  intro w
  rw [common,eq,History.instCut_cons]
  exact sup_le
    (S.tape.sol_shift_clears (m:=m.map I.lift) _ hf (sub_add_cancel ..).le)
    ((I.le_sec_aux k.tail k.head eq w).trans
      (S.tape.sol_cons (m:=m.map I.lift) (I.small k.head) _ _))


/-- Identification of solutions for histories of bounded cuts. -/
theorem identify (k : P.Valid B) : I.sect B P.hi = S.tape.sol (B.instCut I.lift) := by
  induction B with
  | nil =>
    rw [History.instCut_nil,S.tape.sol_nil]
    funext w
    apply eq_of_len_eq le_top
    rw [I.count k P.bounded_hi,P.count_nil]
    exact (S.V_vol w).symm
  | cons m B ih =>
    obtain ⟨f,hf⟩ := D.exists_clears m.v m.nonneg
    have le := I.common_sol k hf (ih k.tail)
    funext w
    refine tendsto_nhds_unique
      ((I.closed k).tendsto_comap (I.common_dist k hf) w)
      ((S.tape.prefixClosed_sol _).tendsto_comap ((I.common_dist k hf).congr' ?_) w)
    filter_upwards [I.len_match k] with v hv
    rw [dist_rank_of_le (I.common_le k hf v), dist_rank_of_le (le v),hv]

theorem value (k : P.Valid B) (w) :
    len (S.tape.sol (B.instCut I.lift) w) = P.count B P.hi w := by
  rw [← I.identify k, I.count k P.bounded_hi]

theorem degree_le (k : P.Valid B) (hx : P.Bounded X) :
    P.degree B X ≤ S.tape.deg (B.instCut I.lift) (I.lift X) := by
  apply ge_of_tendsto (S.tape.sec_growth _ (I.small hx))
  filter_upwards [eventually_ge_atTop 0] with w hw
  rw [le_sub_iff_add_le,I.len_lift hx.good]
  apply le_trans _ (len_mono (I.le_sec_aux k hx (I.identify k) w))
  simpa [I.count k hx,max_eq_left hw] using k.lower hx w


theorem hit (k : P.Valid B) {w} (hw : 0 ≤ w) :
    ∃ X, P.Bounded X ∧ S.tape.Opt (B.instCut I.lift) w (I.lift X) ∧
      I.sect B X w = S.tape.sol (B.instCut I.lift) w := by
  obtain ⟨X,hx,score,count⟩ := k.hit hw
  refine ⟨X,hx,⟨I.small hx,?_⟩,?_⟩
  · apply (S.tape.le_len_sol _ (I.small hx) _).antisymm
    rw [I.value k,score,I.len_lift hx.good]
    exact add_le_add (I.degree_le k hx) le_rfl
  · rw [← I.identify k]
    apply eq_of_len_eq (I.inside k hx w)
    rw [I.count k hx,I.count k P.bounded_hi,count]

end Image
end Pack
end OAI.NumberTheory.ShaFiniteness
