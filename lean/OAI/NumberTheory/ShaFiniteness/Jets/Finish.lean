module
public import OAI.NumberTheory.ShaFiniteness.Jets.Extras
public import OAI.NumberTheory.ShaFiniteness.Jets.Walk

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets
open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

section
variable {A B : Obj.{0}} [HIdx A] [HIdx B] {p : HP A B} {K : Type} [Field K]
    [NumberField K] {n : ℕˢ}

lemma Plain.one : Plain n p (1 : Op A K Gate) :=
  ⟨OnPort.one,Op.pure_one,Op.rat_one,isUnit_one⟩

lemma Plain.mul [Fits A n] {X Y : Op A K Gate} (h : Plain n p X) (k : Plain n p Y) :
    Plain n p (X * Y) :=
  ⟨h.onPort.mul k.onPort,h.pure.mul k.pure,h.rat.mul k.rat,h.unit.mul k.unit⟩

end

namespace Workshop

variable {E : Geo} {u : Param} {M : Type} {D : ActData E u} {s : ℝ}
    (W : Workshop D s) (J : ArchKit D.arena)
    (l : Layout u M) (S : Switch D.arena M) (c : Caliber E u)

def drag (i : u.Index) (t : u.Γ) : D.script.R :=
  W.term l S i (D.arena.iso t) none * Op.gate (l.shift (fun m => -(S.β i m • t)))

lemma shift_term (i P a f) : Commute (Op.gate (l.shift f)) (W.term l S i P a) :=
  let h := W.shift_bend l S i f
  ((inverseR h).mul_right ((W.raw_pure ..).commute _).symm).mul_right h

set_option backward.isDefEq.respectTransparency false in
lemma drag_ord (i : Fin u.cap) (t : u.Γ) :
    W.drag l S (some i) t = W.raw S (some i) (D.arena.iso t) none := by
  let f := fun m => S.β (some i) m • t
  rw [drag, ← turn_raw, W.turn_shift l S (some i) (W.raw_pure ..) (l.shift f),
    mul_assoc, ← Op.gate_mul, ← l.shift_add, show (fun m => -_) = -f from rfl,
    add_neg_cancel,l.shift_zero,Op.gate_one,mul_one]
  intro x y g he
  rw [W.raw_center S (some i) (S.site_t _ _), mount_coeff he] at he
  have hj := (W.js (some i)).dyadic
  standardize with hj he
  have hc := (S.site_t (some i) t).stem_copy hj
  rw [Subtype.ext_iff, hc _ _, Packet.center_grid] at he
  split at he
  next hok =>
    rw [← hok,Switch.gates, gates,gates, ← l.shift_add]
    refine congrArg _ (funext fun m => ?_)
    rw [map_add]
    change _ • D.arena.iso.symm (_ + D.arena.iso t) = _
    rw [map_add,AddEquiv.symm_apply_apply,smul_add]; rfl
  exact (he rfl).elim


private lemma shift_sum (f : u.Index → M → u.Γ) :
    (Op.gate (l.shift (fun m => -(∑ i, f i m))) : D.script.R) =
      run (wheel u) (fun i => Op.gate (l.shift (fun m => -(f i m)))) := by
  have h : (wheel u).toFinset = Finset.univ := by ext i; cases i <;> simp [wheel]
  rw [← h]
  clear h
  have nd := wheel_nd u
  generalize wheel u = L at nd ⊢
  induction L with
  | nil => simp; change Op.gate (l.shift 0) = _; simp
  | cons i L ih =>
    rw [List.nodup_cons] at nd
    rw [List.toFinset_cons,run_cons,← ih nd.2, ← Op.gate_mul, ← l.shift_add]
    refine congrArg (Op.gate ∘ l.shift) (funext fun m => ?_)
    rw [Finset.sum_insert (by simpa using nd.1),neg_add]; rfl

lemma final_drag (σ) (t : u.Index → u.Γ) :
    W.ride l S σ (fun i => D.arena.iso (t i)) (fun _ => none) *
      Op.gate (perm D l σ) *
      Op.gate (l.shift (fun m => -(∑ i, S.β i m • t i))) =
        run (wheel u) (fun i => W.drag l S i (t i)) := by
  unfold ride drag
  rw [mul_assoc _ (Op.gate ((perm D l σ)⁻¹)), ← Op.gate_mul, inv_mul_cancel, Op.gate_one, mul_one,
    shift_sum (f := fun i m => S.β i m • t i),run_mul (wheel_nd u)]
  · rfl
  exact fun _ _ _ => W.shift_term ..

private abbrev FOp (D : ActData E u) (s : ℝ) :=
  HMatrix (Station u D.n s none) (Station u D.n s none) D.K

@[internal] private def FM (c : ℝ) (B : FOp D s) : Prop :=
  ★[j := u.j D.n s none](Margin (fun x y => x.1 = y.1) (j * c) B)

private lemma fm_side {c B} (hb : FM (D := D) (s := s) c B) :
    Plain D.n W.pool (mount D.script (W.station none) B) ∧
      W.turn l S none (mount D.script (W.station none) B) =
        mount D.script (W.station none) B := by
  have hc : ((u.j D.n s none : ℝˢ) * std c) ≼ (D.n : ℝˢ) := by trop [(W.js none).bdd]
  have hp : Plain D.n (W.station none) (mount D.script (W.station none) B) := by
    refine mount_plain ?_ ?_ hc
    · standardize with hb; exact hb.tag
    · standardize with hb; exact hb.unit
  refine ⟨⟨hp.onPort.larger,hp.pure,hp.rat,hp.unit⟩,
    W.turn_fixed l S none mount_pure (fun _ _ _ h => ?_)⟩
  rw [mount_coeff h] at h
  standardize with hb h
  exact hb.shape _ _ h

@[internal] private def FMat (t : u.Γ) : FOp D s :=
  ★[j := u.j D.n s none](J.tor (u.lvl none) j t)

include W in
private lemma f_short (t : u.Γ) :
    ∃ cost, ∃ L R : FOp D s, FM cost L ∧ FM cost R ∧
      short u (shaft (S.fixture none) (D.arena.iso t) (u.j D.n s none) -
        L * FMat (c.arch D.arena) t * R) := by
  obtain ⟨cost,h⟩ := (S.fixture none).endpoint c t (patchLength u)
  refine ⟨cost,?_⟩
  have hj := (W.js none).dyadic
  have hd := patchLength_dvd (W.js none) u
  standardize with hj hd
  obtain ⟨L,R,hL,hR,hk⟩ := h _ hj hd
  refine ⟨L,R,hL,hR,(Nat.mul_le_mul_right (patchLength u) hk).trans ?_⟩
  rw [mul_right_comm,Nat.div_mul_cancel hd,card_coord]

lemma end_short (t : u.Γ) :
    ∃ P Q, Plain D.n W.pool P ∧ Plain D.n W.pool Q ∧
      Low D.n (tiny u)
        (W.term l S none (D.arena.iso t) none -
          P * W.testF (c.arch D.arena) l (S.β none) t * Q) := by
  obtain ⟨cost,L,R,hL,hR,h⟩ := f_short W S c t
  obtain ⟨sl,tl⟩ := fm_side W l S hL
  obtain ⟨sr,tr⟩ := fm_side W l S hR
  refine ⟨_,_,sl,sr,?_⟩
  rw [← tl, ← tr, ← W.turn_testF _ l S t, ← turn_raw, ← map_mul, ← map_mul, ← map_sub]
  have rf := (W.frameF_valid (c.arch D.arena) t).good.rat
  have hp := S.site_t none t
  have r := (W.raw_rat S none hp none).sub ((sl.rat.mul rf).mul sr.rat)
  rw [show (W.frameF (c.arch D.arena) t).raw =
    mount D.script (W.station none) (FMat (c.arch D.arena) t) by
      rw [mount_apply]; change Op.inflate _ (ArchKit.torOp ..) = _
      refine congrArg (Op.inflate _) ?_
      standardize; rfl,
    W.raw_center S none hp,← map_mul,← map_mul,← map_sub] at r ⊢
  exact W.turn_low l S none h r

lemma endpoint (σ : D.script.Br) (t : u.Index → u.Γ) :
    Endpoint W (c.arch D.arena) l S σ t
      (W.ride l S σ (fun i => D.arena.iso (t i)) (fun _ => none)) := by
  have hp x := S.site_t x (t x)
  refine ⟨W.eligible l S hp _ _, W.onPool l S hp _, ?_⟩
  obtain ⟨P,Q,pl,pr,h⟩ := W.end_short l S c (t none)
  let f i := W.drag l S i (t i)
  let R := run ((List.finRange u.cap).map some) f
  have r : Plain D.n W.pool R := by
    unfold R run
    rw [List.map_map]
    apply run_closed Plain.one Plain.mul
    intro i
    rw [Function.comp_apply]
    unfold f
    rw [drag_ord]
    have hi := hp (some i)
    exact ⟨(W.raw_station S _ hi).larger, W.raw_pure ..,
      W.raw_rat S _ hi _, W.raw_unit S _ _ hi⟩
  refine ⟨P,Q*R,pl,pr.mul r,?_⟩
  rw [final_drag,wheel,run_cons,drag, ← (W.shift_term ..).eq,
    (pl.pure.commute _).left_comm, ← mul_assoc _ Q, mul_assoc _ _ Q, ← sub_mul, ← mul_sub]
  exact (h.mul_left (Op.rat_gate _)).mul_right r.rat

end Workshop
end OAI.NumberTheory.ShaFiniteness.Jets
