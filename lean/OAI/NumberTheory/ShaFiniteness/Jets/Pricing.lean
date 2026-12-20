module
public import OAI.NumberTheory.ShaFiniteness.Jets.Mount
public import OAI.NumberTheory.ShaFiniteness.Jets.Collect
public import OAI.NumberTheory.ShaFiniteness.Jets.Postage
public import OAI.NumberTheory.ShaFiniteness.Jets.OnPort

/-!
## Height per term
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

lemma mount_on {D : Script} {A : Obj.{0}} [HIdx A] {p : HP D.S A}
    {X : HMatrix A A D.K} : OnPort p (mount D p X) := ⟨_,rfl⟩

variable {E : Geo} {u : Param} {M : Type}

/-- Budget share in the switch center. -/
def share (u : Param) (s : ℝ) : u.Index → ℝ
  | none => s * u.X ^ 38
  | some _ => s / u.cap

def Normal (E : Geo) (u : Param) : Prop :=
  asum (fun w => Real.log (E.slack w)) ≤ u.L

lemma allowance_limit (h : Normal E u) {s : ℝ} (hs : 0 < s)
    (i : u.Index) (P) (hp : height E P ≤ u.allowance i)
    {j n : ℝ} (hj : 0 ≤ j) (hle : j ≤ 2 * (n * u.jScale s i)) (hn : 0 ≤ n) :
    j * (650 * allowanceBase E (u.lvl i) P) ≤ n * share u s i := by
  let b : ℝ := i.elim (u.X^33) (fun _ => u.X^(151*Param.B))
  have hb : 650 * allowanceBase E (u.lvl i) P ≤ b := by
    have hc : allowanceBase E (u.lvl i) P ≤ 3 * u.L + 2 * Real.log (u.lvl i) +
        (u.lvl i:ℝ)^2 * u.allowance i :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) le_rfl)
        (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
    apply (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 650)).trans
    cases i <;> simp only [Param.lvl, Param.allowance, b, Option.elim]
    all_goals money only
  apply (mul_le_mul_of_nonneg_left hb hj).trans
  cases i <;> simp only [share, Param.jScale,b,Option.elim] at * <;> money only [hle,hs,hn]

variable {D : ActData E u} {s : ℝ}

section

variable {K : Amb} [NumberField K] [IsGalois ℚ K]
  {A : Arena E u K} {d : ℕ} [NeZero d] (F : Fixture A d)
  (P : Pt)

@[internal] def shaft (j : ℕˢ) : HMatrix (HCoord d j) (HCoord d j) K :=
  ★(F.stem P j)

end

namespace Workshop

variable (W : Workshop D s) (l : Layout u M) (S : Switch D.arena M)
  (i : u.Index)

include W in
lemma js : Sized D.n (u.j D.n s i) (u.jScale s i) :=
  u.j_sized D.large W.pos i
include W in
lemma ks : Sized D.n (u.k D.n s) (s * u.L^2) :=
  u.k_sized D.large W.pos

include W in
lemma coarse (c : ℝ) :
    ((↑(u.j D.n s i + u.k D.n s) : ℝˢ) * std c) ≼ (D.n : ℝˢ) := by
  rw [show (↑(u.j D.n s i + u.k D.n s) : ℝˢ) = u.j D.n s i + (u.k D.n s : ℝˢ) by standardize; simp]
  trop [(W.js i).bdd, W.ks.bdd]

lemma both_fst : hpSub (W.both i) hpFst = W.station i := hpPair_fst _

lemma raw_pure (P a) : (W.raw S i P a).Pure := by rw [raw_mount]; exact mount_pure

lemma raw_on (P a) : OnPort (W.both i) (W.raw S i P a) := ⟨_,rfl⟩

variable {P : Pt} (hp : (S.fixture i).Site P)

include hp

lemma raw_rat (a) : (W.raw S i P a).Rat D.n := by
  obtain ⟨c,hc⟩ := hp.forward_tag a
  rw [raw_mount,mount_apply]
  apply HTag.rat _ (W.coarse i c)
  have hj := (W.js i).dyadic
  standardize with hj
  exact hc hj _

lemma term_rat (a) : (W.term l S i P a).Rat D.n :=
  ((W.bend_inv_good l S i).rat.mul (W.raw_rat S i hp a)).mul (W.bend_good l S i).rat

lemma raw_center :
    W.raw S i P none = mount D.script (W.station i) (shaft (S.fixture i) P (u.j D.n s i)) := by
  have e : rawMat (s := s) S i P none = hpInflate hpFst (shaft (S.fixture i) P _) := by
    have hj := (W.js i).dyadic
    standardize with hj
    ext x y : 2
    rw [hp.forward_none hj,Port.infM,Port.vary,Matrix.of_apply]
    rcases x with ⟨_,_⟩; rcases y with ⟨_,_⟩; simp [Port.Fiber,Port.fst]
  rw [raw_mount,e,
    mount_apply, ← Op.inflate_ofMatrix, ← Op.inflate_subport, both_fst,mount_apply]

lemma raw_station : OnPort (W.station i) (W.raw S i P none) := by
  rw [W.raw_center S i hp]; exact mount_on

omit hp

lemma term_zero : W.term l S i 0 none = 1 := by
  have H : shaft (S.fixture i) 0 (u.j D.n s i) = 1 := by
    have hj := (W.js i).dyadic
    standardize with hj
    exact (S.fixture i).stem_zero hj
  rw [term,W.raw_center S i (S.fixture i).zero,H,map_one,mul_one]
  exact Ring.inverse_mul_cancel _ (W.bend_unit ..)

lemma raw_clears (σ : D.script.Br) (h : Normal E u) :
    Clears D.n (share u s i) (W.raw S i (S.z i σ) none) := by
  have hz := S.site_z i σ
  rw [W.raw_center S i hz,mount_apply]
  apply HTag.clears
  have hj := (W.js i).dyadic
  have he := (W.js i).upper
  standardize with hj he
  exact (hz.stem_tag hj).mono (allowance_limit h W.pos i _ (S.z_height i σ)
    (Nat.cast_nonneg _) he (Nat.cast_nonneg _))

lemma term_clears (σ : D.script.Br) (h : Normal E u) :
    Clears D.n (share u s i) (W.term l S i (S.z i σ) none) := by
  rw [term,bend_eq,Arch.Frame.bend_inverse]
  have H g : Clears D.n 0 ((W.hubFrame i).bend g) :=
    Clears.free (Arch.Frame.bend_good ..) (Arch.Frame.bend_cost ..)
  exact (((H _).mul (W.raw_clears S i σ h)).mul (H _)).mono (by simp)

end Workshop
end OAI.NumberTheory.ShaFiniteness.Jets
