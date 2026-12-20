module

public import OAI.NumberTheory.ShaAV.SF.Jets.Mount
public import OAI.NumberTheory.ShaFiniteness.Jets.Pricing

/- Modified from ShaFiniteness.Jets.Pricing; see also credits in ShaFiniteness. -/

/-!
## Height per term
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

variable {u : ParamV} {M : Type}

/-- Budget share in the switch center. -/
def shareV (u : ParamV) (s : ℝ) : u.Index → ℝ
  | none => s * u.X ^ 38
  | some _ => s / u.cap

private lemma charge_limit {s : ℝ} (hs : 0 < s)
    (i : u.Index) {j n : ℝ} (hle : j ≤ 2 * (n * u.jScale s i)) (hn : 0 ≤ n) :
    j * Raw.charge u i ≤ n * shareV u s i := by
  cases i <;> simp only [Raw.charge, shareV, ParamV.jScale] at * <;> money only [hle,hs,hn]

namespace WorkshopV

variable {D : ActDataV u} {s : ℝ}

variable (W : WorkshopV D s) (F : Raw.Factory D.arena) (l : LayoutV u M) (S : SwitchV D.arena M)
  (i : u.Index)

include W in
lemma js : Sized D.n (u.j D.n s i) (u.jScale s i) :=
  u.j_sized D.large W.pos i
include W in
lemma ks : Sized D.n (u.k D.n s) (s * u.L^2) :=
  u.k_sized D.large W.pos

include W in
lemma coarse (c : ℝ) :
    ((u.j D.n s i : ℝˢ) + u.k D.n s) * std c ≼ (D.n : ℝˢ) := by
  trop [(W.js i).bdd, W.ks.bdd]

lemma both_fst : hpSub (W.both i) hpFst = W.station i := hpPair_fst _

lemma raw_pure (P a) : (W.raw F i P a).Pure := by rw [raw_mount]; exact mount_pure

lemma raw_on (P a) : OnPort (W.both i) (W.raw F i P a) := ⟨_,rfl⟩

variable {P : D.arena.Zone} (hp : (F.table i).Site P)

include hp

lemma raw_rat (a) : (W.raw F i P a).Rat D.n := by
  obtain ⟨c,hc⟩ := (F.table i).forward_tag hp a
  rw [raw_mount,mount_apply]
  apply HTag.rat _ (W.coarse i c)
  have hj := W.late i hc
  standardize with hj
  exact hj _

lemma term_rat (a) : (W.term F l S i P a).Rat D.n :=
  ((W.bend_inv_good l S i).rat.mul (W.raw_rat F i hp a)).mul (W.bend_good l S i).rat

omit hp in
@[internal] def shaft (P : D.arena.Zone) :
    HMatrix (StationV u D.n s i) (StationV u D.n s i) D.K :=
  ★[j := u.j D.n s i]((F.table i).stem P j)

lemma raw_center :
    W.raw F i P (F.quiet i) = mount D.script (W.station i) (shaft F i P) := by
  have e : rawMat (s := s) F i P (F.quiet i) = hpInflate hpFst (shaft F i P) := by
    have hj := W.late i (F.table i).runs
    standardize with hj
    ext x y : 2
    rw [Raw.Factory.quiet,hj.forward_still hp,Port.infM,Port.vary,Matrix.of_apply]
    rcases x with ⟨_,_⟩; rcases y with ⟨_,_⟩; simp [Port.Fiber,Port.fst]
  rw [raw_mount,e,
    mount_apply, ← Op.inflate_ofMatrix, ← Op.inflate_subport, both_fst,mount_apply]

lemma raw_station : OnPort (W.station i) (W.raw F i P (F.quiet i)) := by
  rw [W.raw_center F i hp]; exact mount_on

omit hp

lemma term_zero : W.term F l S i 0 (F.quiet i) = 1 := by
  have H : shaft (s := s) F i 0 = 1 := by
    have hj := W.late i (F.table i).runs
    standardize with hj
    exact hj.stem_zero
  rw [term,W.raw_center F i (F.table i).zero,H,map_one,mul_one]
  exact Ring.inverse_mul_cancel _ (W.bend_unit ..)

lemma raw_clears (σ : D.script.Br) :
    Clears D.n (shareV u s i) (W.raw F i (S.z i σ) (F.quiet i)) := by
  have hz := F.site_z S i σ
  rw [W.raw_center F i hz,mount_apply]
  apply HTag.clears
  have hj := W.late i (F.table i).runs
  have he := (W.js i).upper
  standardize with hj he
  exact (hj.stem_tag S i rfl σ).mono (charge_limit W.pos i he (Nat.cast_nonneg _))

lemma term_clears (σ : D.script.Br) :
    Clears D.n (shareV u s i) (W.term F l S i (S.z i σ) (F.quiet i)) := by
  rw [term,bend_eq,Arch.FrameV.bend_inverse]
  have H g : Clears D.n 0 ((W.hubFrame i).bend g) :=
    Clears.free (Arch.FrameV.bend_good ..) (Arch.FrameV.bend_cost ..)
  exact (((H _).mul (W.raw_clears F S i σ)).mul (H _)).mono (by simp)

end WorkshopV
end OAI.NumberTheory.ShaFiniteness.Jets
