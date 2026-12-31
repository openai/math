module

public import OAI.NumberTheory.Langlands.Profile.Pull
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Raking.Bite
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.SceneDefs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Seam
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws

/-!
# Fitting pairs of slot tests; generic control rectangles

Take two rectangles possibly unrelated, with mass prescribed on the left,
resp. right. We translate the first one to construct exact controls;
both will be used later for transversality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Raking

open Langlands

open Langlands.Profile Langlands.TimeGroup

/-! ## Spaced runs of slots -/

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]

private def Run (P F : Profile G) (z : ℕ → TimeGroup G) : Prop :=
  (∀ i, Disjoint P (F.right (z i))) ∧ Pairwise (Function.onFun Disjoint (fun i => F.right (z i)))

private theorem run (P H J : Profile G) : ∃ z, Run P H z ∧ Run 0 J z := by
  let K := tsupport P ∪ tsupport H ∪ tsupport J
  have hc : IsCompact K :=
    (P.hasCompactSupport.union H.hasCompactSupport).union J.hasCompactSupport
  obtain ⟨r, hr⟩ := (hc.image continuous_fst.toAdd.abs).bddAbove
  let R := max r 0
  have hR : 0 ≤ R := le_max_right ..
  have hK : ∀ x ∈ K, |x.1.toAdd| ≤ R := fun x hx => (hr ⟨x, hx, rfl⟩).trans (le_max_left ..)

  let z (i : ℕ) := tauBack (G := G) (i * (2 * R + 1))
  have hz (F F' : Profile G) (hf : tsupport F ⊆ K) (hf' : tsupport F' ⊆ K)
      {i j : ℕ} (hij : i < j) : Disjoint (F.right (z i)) (F'.right (z j)) := by
    rw [disjoint_iff]
    ext x
    change min (F (x * (z i)⁻¹)) (F' (x * (z j)⁻¹)) = 0
    rw [le_antisymm_iff]
    refine ⟨?_, le_min (F.nonneg_apply _) (F'.nonneg_apply _)⟩
    by_contra! hh
    obtain ⟨hi, hj⟩ := lt_min_iff.mp hh
    have h1 := (abs_le.mp (hK _ (hf (subset_tsupport _ hi.ne')))).1
    have h2 := (abs_le.mp (hK _ (hf' (subset_tsupport _ hj.ne')))).2
    have h3 := mul_le_mul_of_nonneg_right (by exact_mod_cast hij : (i:ℝ) + 1 ≤ j)
      (by linarith : 0 ≤ 2 * R + 1)
    simp [z] at h1 h2
    linarith
  have hp : tsupport P ⊆ K := fun _ hx => .inl (.inl hx)
  have hh : tsupport H ⊆ K := fun _ hx => .inl (.inr hx)
  have hj : tsupport J ⊆ K := fun _ hx => .inr hx
  refine ⟨fun i => z (i + 1), ⟨fun i => ?_, ?_⟩, ⟨fun _ => disjoint_bot_left, ?_⟩⟩
  · simpa [z] using hz P H hp hh (Nat.zero_lt_succ i)
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact hz H H hh hh (Nat.succ_lt_succ h)
    · exact (hz H H hh hh (Nat.succ_lt_succ h)).symm
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact hz J J hj hj (Nat.succ_lt_succ h)
    · exact (hz J J hj hj (Nat.succ_lt_succ h)).symm

private theorem Run.mass [CompactSpace G] {P F : Profile G} {z}
    (h : Run P F z) (I : Finset ℕ) :
    (P ⊔ I.sup (fun i => F.right (z i))).mass = P.mass + I.card * F.mass := by
  induction I using Finset.induction with
  | empty => simp
  | @insert i I hi ih =>
    have hd : Disjoint (F.right (z i)) (P ⊔ I.sup (fun j => F.right (z j))) :=
      disjoint_sup_right.mpr ⟨(h.1 i).symm, Finset.disjoint_sup_right.mpr fun _ hj =>
        h.2 (ne_of_mem_of_not_mem hj hi).symm⟩
    rw [Finset.sup_insert, sup_left_comm, Finset.card_insert_of_notMem hi,
      ← add_zero (Profile.mass (_ : Profile G)), ← mass_zero (G := G),
      ← show _ = (0 : Profile G) from disjoint_iff.mp hd,
      mass_sup_add_mass_inf, ih, mass_right, Nat.cast_add, Nat.cast_one]
    ring

open Langlands.FundamentalCurve Langlands.ArithmeticIntersections

variable {B : Base} {T : Tower B} {c : Backdrop T} {A : T.Atlas}
    {d e : ℝ}

/-! ## Two-sided tests -/

def Test (M : (c.seat A).Seam d e) (H J : Profile T.K) : Prop :=
  ∀ z, M.D ≤ (A.label.kernel d (H.right z)).tensor ⊤ ⊔
    Sb.tensor ⊤ (A.label.kernel e (J.right z))

structure Fit (M : (c.seat A).Seam d e) : Prop where
  e_pos : 0 < e
  le : e ≤ d
  pos : 0 < M.m
  mass : M.B.mass = e - M.m
  left : ∃ H J, Test M H J ∧ H.mass = M.m ∧ 0 < J.mass ∧ J.mass ≤ e
  right : ∃ H J, Test M J H ∧ H.mass = M.m ∧ 0 < J.mass ∧ J.mass ≤ d

theorem fit [SecondCountableTopology T.K]
    {M : (c.seat A).Seam d e} (he : 0 < e) (hle : e ≤ d)
    (pos : 0 < M.m) (mass : M.B.mass = e - M.m)
    {f : Profile T.K} (hf : LowerSemicontinuous f)
    (hu : M.m < f.mass) (hv : M.m < f.moment)
    (hr : ∀ H J, f.Rect J H → M.D ≤ (A.label.kernel d H).tensor ⊤ ⊔
        Sb.tensor ⊤ (A.label.kernel e J)) :
    Fit M := by
  refine ⟨he, hle, pos, mass, ?_, ?_⟩
  · obtain ⟨H, J, h, r⟩ := bite' hf pos.le hv he
    exact ⟨H, J, fun z => hr _ _ (h.right z), r⟩
  · obtain ⟨H, J, h, r⟩ := bite hf pos.le hu (he.trans_le hle)
    exact ⟨H, J, fun z => hr _ _ (h.right z), r⟩

variable [B.Valid] [A.Valid]

theorem seat_slot (c : Backdrop T) (w : ℝ) (P : Profile c.sky.G) :
    (c.seat A).l.kernel w P = A.label.kernel w (P.pull c.q.proj) :=
  A.labelValid.kernel_post A.tapeValid _ c.q.proj_surjective w P

variable [LevelSourceAPI] [T.Valid] [SecondCountableTopology T.K] {w : ℝ}

private theorem slot_sup (hw : 0 ≤ w) (P : Profile T.K)
    (F : ℕ → Profile T.K) (I : Finset ℕ) :
    A.label.kernel w (P ⊔ I.sup F) =
      A.label.kernel w P ⊓ I.inf (fun i => A.label.kernel w (F i)) := by
  have h (F G) : A.label.kernel w (F ⊔ G) = A.label.kernel w F ⊓ A.label.kernel w G :=
    A.isTape.source_good.ker_sup hw F G
  induction I using Finset.induction with
  | empty => simp
  | insert _ _ _ ih =>
    rw [Finset.sup_insert, Finset.inf_insert, sup_left_comm, h, ih, inf_left_comm]

variable [A.Unit]

theorem rank_tape (hw : 0 ≤ w) :
    (A.tape.T w).rank = w := by
  have hr : (A.tape.T w).rank = A.tape.mult * w :=
    A.isTape.source_good.source.rank hw
  rw [hr, A.mult, one_mul]

theorem rank_slot (hw : 0 ≤ w) (P : Profile T.K) :
    rk (A.label.kernel w P) = max (w - P.mass) 0 := by
  have hr : rk (A.label.kernel w P) = A.tape.mult * max (w - P.mass) 0 :=
    A.isTape.source_good.rk_ker hw _
  rw [hr, A.mult, one_mul]

theorem Fit.controls {M : (c.seat A).Seam d e} (h : Fit M) :
    Nonempty M.Controls := by
  obtain ⟨H, J, hr, hm, hj, -⟩ := h.left
  have he := h.e_pos.le
  have hd := he.trans h.le
  let P := M.B.pull c.q.proj
  have hp : P.mass = e - M.m := (mass_pull _ _ c.q.proj_surjective).trans h.mass
  obtain ⟨z, hH, hJ⟩ := run P H J
  refine ⟨⟨_, _, ?_, ?_, fun i => hr (z i)⟩⟩
  · intro I
    have hroom : 0 ≤ d - P.mass := sub_nonneg.mpr (by
      rw [hp]; exact (sub_le_self _ h.pos.le).trans h.le)
    rw [seat_slot, gap, ← slot_sup hd, rank_slot hd, rank_slot hd, max_eq_left hroom,
      hH.mass, hm, hp]
    rcases le_total (I.card * M.m) (d - e + M.m) with h|h
    · rw [min_eq_left h, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_right (by linarith)]
      ring
  · obtain ⟨r, hr⟩ := exists_nat_gt (e / J.mass)
    refine ⟨r, fun I hi => ?_⟩
    have hle : e ≤ I.card * J.mass :=
      (div_le_iff₀ hj).mp (hr.le.trans (by exact_mod_cast hi))
    have hk : A.label.kernel e 0 = ⊤ := A.isTape.source_good.ker_zero he
    rw [← top_inf_eq (I.inf _), ← hk, ← slot_sup he]
    apply A.isTape.source_good.ker_bot he
    rw [hJ.mass, mass_zero, zero_add]
    exact hle

end OAI.NumberTheory.Langlands.GaloisReciprocity.Raking
