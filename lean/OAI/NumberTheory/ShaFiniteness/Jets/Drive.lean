module
public import OAI.NumberTheory.ShaFiniteness.Jets.Pricing

/-!
## Eligibility and cost of forward transfers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits EC NSA Pas Classical

section
variable {R I : Type*} [Monoid R]

def run (L : List I) (f : I → R) : R := (L.map f).prod

lemma run_congr {L : List I} {f g : I → R} (h : ∀ i ∈ L, f i = g i) :
    run L f = run L g :=
  congrArg List.prod (List.map_congr_left h)

@[simp] lemma run_nil (f : I → R) : run [] f = 1 := by simp [run]

@[simp] lemma run_cons (i : I) (L : List I) (f : I → R) :
    run (i :: L) f = f i * run L f := by simp [run]

@[simp] lemma run_append (L L' : List I) (f : I → R) :
    run (L ++ L') f = run L f * run L' f := by simp [run]

lemma run_closed {p : R → Prop} {L : List I} {f : I → R}
    (h : p 1) (hm : ∀ {x y}, p x → p y → p (x*y))
    (hf : ∀ i, p (f i)) : p (run L f) := by
  induction L with
  | nil => simpa
  | cons i L ih => simpa using hm (hf i) ih

lemma run_one (L : List I) : run L (fun _ => (1:R)) = 1 := by simp [run]

lemma run_commute {L : List I} {f : I → R} {x : R}
    (h : ∀ i ∈ L, Commute x (f i)) : Commute x (run L f) := by
  apply Commute.list_prod_right
  simpa

lemma run_mul {L : List I} (hne : L.Nodup) (f g : I → R)
    (h : ∀ i j, i ≠ j → Commute (g i) (f j)) :
    run L (fun i => f i * g i) = run L f * run L g := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.nodup_cons] at hne
    rw [run_cons, run_cons, run_cons, ih hne.2]
    exact (run_commute (fun j hj => h i j (by rintro rfl; exact hne.1 hj))).mul_mul_mul_comm _ _

end

lemma inverseR {R : Type*} [MonoidWithZero R] {x y : R} (h : Commute x y) :
    Commute x (Ring.inverse y) := by
  by_cases hy : IsUnit y
  · obtain ⟨_,rfl⟩ := hy
    rw [Ring.inverse_unit]
    exact h.units_inv_right
  rw [Ring.inverse_non_unit _ hy]; simp

lemma inverseL {R : Type*} [MonoidWithZero R] {x y : R} (h : Commute x y) :
    Commute (Ring.inverse x) y := (inverseR h.symm).symm

namespace TwoWay

variable {S : Obj.{0}} [HIdx S] {K : Type} [Field K] [NumberField K] {n : ℕˢ}

lemma one : TwoWay n (1 : Op S K Gate) := by simp [TwoWay]

lemma gate (g : Gate) : TwoWay n (Op.gate g : Op S K Gate) := by
  rw [TwoWay, (gate_info g).2]
  exact ⟨(gate_info g).1, Op.rat_gate _, Op.rat_gate _⟩

lemma mul [Fits S n] {X Y : Op S K Gate} (h : TwoWay n X) (h' : TwoWay n Y) :
    TwoWay n (X*Y) :=
  ⟨h.1.mul h'.1, h.2.1.mul h'.2.1, by
    rw [Ring.inverse_mul (.inl h.1)]
    exact h'.2.2.mul h.2.2⟩

end TwoWay

lemma wheel_nd (u : Param) : (wheel u).Nodup := by
  rw [wheel, List.nodup_cons]
  exact ⟨by simp, (List.nodup_finRange _).map (by simp [Function.Injective])⟩

lemma wheel_length (u : Param) : (wheel u).length = u.cap+1 := by simp [wheel]

variable {E : Geo} {u : Param} {M : Type} {D : ActData E u} {s : ℝ}

lemma shift_commute (l : Layout u M) (f g) : Commute (l.shift f) (l.shift g) := by
  rw [Commute,SemiconjBy,← l.shift_add,← l.shift_add,add_comm]

namespace Workshop

variable (W : Workshop D s) (l : Layout u M) (S : Switch D.arena M)

lemma bend_bend (i j) : Commute (W.bend l S i) (W.bend l S j) := by
  rw [Commute, SemiconjBy]
  simp only [bend,twist,Op.inflate_control,Op.control_mul]
  apply congrArg Op.control
  standardize
  funext
  simp only [Function.comp_apply, Switch.gates,gates]
  exact (shift_commute l _ _).eq

lemma shift_bend (i) (f : M → u.Γ) : Commute (Op.gate (l.shift f)) (W.bend l S i) := by
  rw [Commute, SemiconjBy, ← Op.control_const]
  simp only [bend,twist,Op.inflate_control,Op.control_mul]
  apply congrArg Op.control
  standardize
  funext
  simp only [Function.comp_apply, Switch.gates,gates]
  exact (shift_commute l _ _).eq

lemma bend_station (i) : OnPort (W.station i) (W.bend l S i) := ⟨_,rfl⟩

lemma raw_bend {i j} (hne : i ≠ j) (P a) :
    Commute (W.raw S i P a) (W.bend l S j) :=
  (W.raw_on ..).commute (W.raw_pure ..) (W.bend_station ..) (W.orth_both hne.symm).symm

lemma bend_term {i j} (hne : i ≠ j) (P a) :
    Commute (W.bend l S i) (W.term l S j P a) :=
  let h := W.bend_bend l S i j
  ((inverseR h).mul_right (W.raw_bend l S hne.symm P a).symm).mul_right h

/-- We only need commutation with a term that hasn't begun its path. -/
lemma center_term {i j} (hne : i ≠ j) {P} (hp : (S.fixture i).Site P) (Q a) :
    Commute (W.term l S i P none) (W.term l S j Q a) :=
  let h := W.bend_term l S hne Q a
  let k := W.raw_bend l S hne P none
  let g := (W.raw_station S i hp).commute (W.raw_pure ..) (W.raw_on S j Q a) (W.orth_both hne)
  ((inverseL h).mul_left (((inverseR k).mul_right g).mul_right k)).mul_left h

lemma term_supported (i P a) : (W.term l S i P a).Supported l.safe := by
  have h : (W.bend l S i).Supported l.safe := by
    rw [bend_eq]
    apply Arch.Frame.bend_supported
    intro
    simp only [Switch.gates,gates]
    exact l.mark_shift _
  exact (h.inverse.mul_subgroup ((W.raw_pure ..).supported_subgroup l.safe)).mul_subgroup h

private lemma eligible_of {safe : Subgroup Gate} {X : D.script.R} (hs : X.Supported safe)
    {L R C : D.script.R} (hl : TwoWay D.n L) (hr : TwoWay D.n R)
    (hc : C.Rat D.n) (hp : C.Pure) (hu : IsUnit C) (e : X = L*C*R) :
    Eligible D.n safe X :=
  ⟨e.symm ▸ (hl.1.mul hu).mul hr.1, e.symm ▸ (hl.2.1.mul hc).mul hr.2.1,
    hs,hs.inverse, _,_,_,hl,hr,hc,hp,hu,e⟩

variable {P : u.Index → Pt} (hP : ∀ i, (S.fixture i).Site (P i))
include hP

lemma eligible (σ) (a) : Eligible D.n l.safe (W.ride l S σ P a) := by
  let π := (perm D l σ)⁻¹
  let U := wheel u
  have hπ : π ∈ l.safe := l.mark_inv_perm _
  have hs : (W.ride l S σ P a).Supported l.safe :=
    (run_closed (p := fun x : D.script.R => x.Supported l.safe)
      (Op.pure_one.supported_subgroup l.safe)
      Op.Supported.mul_subgroup
      (fun i => W.term_supported l S i (P i) (a i))).mul_subgroup
      ((Op.supported_gate π).mono (Set.singleton_subset_iff.mpr hπ))
  let left i := Ring.inverse (W.bend l S i)
  let center i := W.raw S i (P i) (a i)
  have hL : TwoWay D.n (run U left) := by
    refine run_closed TwoWay.one TwoWay.mul (fun i => ?_)
    unfold left; rw [bend_eq,Arch.Frame.bend_inverse]
    exact Arch.Frame.bend_twoWay ..
  have hR : TwoWay D.n (run U (W.bend l S)) := by
    refine run_closed TwoWay.one TwoWay.mul (fun i => ?_)
    rw [bend_eq]
    exact Arch.Frame.bend_twoWay ..
  refine eligible_of hs hL (hR.mul (TwoWay.gate π)) (C := run U center) ?_ ?_ ?_ ?_
  · exact run_closed Op.rat_one Op.Rat.mul (fun i => W.raw_rat S i (hP i) (a i))
  · exact run_closed Op.pure_one Op.Pure.mul (fun i => W.raw_pure ..)
  · exact run_closed isUnit_one IsUnit.mul (fun i => W.raw_unit S i _ (hP i))
  rw [← mul_assoc, ← run_mul (wheel_nd u), ← run_mul (wheel_nd u)]
  · rfl
  · exact fun _ _ h => (inverseR (W.bend_bend ..)).mul_right (W.raw_bend l S h.symm _ _).symm
  · exact fun _ _ h => inverseR (W.raw_bend l S h _ _)

lemma onPool (σ) : OnPort W.pool (W.ride l S σ P (fun _ => none)) := by
  refine OnPort.mul (run_closed OnPort.one OnPort.mul (fun i => ?_)) (OnPort.gate _)
  apply OnPort.larger (q' := Pool.port _ _ _ i)
  rw [term,bend_inv]
  refine (OnPort.mul ⟨_,rfl⟩ (W.raw_station S i (hP i))).mul (W.bend_station ..)

omit hP

lemma idle (hz : S.z = 0) (σ) :
    W.hub l S σ = Op.gate ((perm D l σ)⁻¹) := by
  simp [hub,ride,hz,term_zero]

lemma clears (h : Normal E u) (σ) :
    Clears D.n (s * u.X^39) (W.hub l S σ) := by
  let f i := W.term l S i (S.z i σ) none
  have k (L : List (Fin u.cap)) :
      Clears D.n (L.length * (s / u.cap)) (run (L.map some) f) := by
    induction L with
    | nil => simpa using (Clears.free Op.good_one (Op.cost_one _) :
        Clears D.n _ (1 : D.script.R))
    | cons i L ih =>
      rw [List.map_cons,run_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
        add_comm,add_mul,one_mul]
      exact (W.term_clears l S (some i) σ h).mul ih
  change Clears _ _ (run (_ :: _) f * _)
  rw [run_cons]
  apply (((W.term_clears l S none σ h).mul (k (List.finRange _))).mul
    (Clears.free (Op.good_gate _) (Op.cost_gate ..))).mono
  rw [share,List.length_finRange]
  money only [W.pos]

end Workshop
end OAI.NumberTheory.ShaFiniteness.Jets
