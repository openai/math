module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Pollen
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.FlagAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Powers
import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Display
import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Margin.Locus
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lace

/-! Single-wire priced powers input to forest. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor

open AG Space _root_.CategoryTheory Hasse
open scoped TensorProduct

variable {R : Roster} {X : Space R.k} {G : GD X}
  {n D b : ℕ} {s : GhostSystem R.p G n}
  [RelPicAPI R.p R.k] [PerfectLocal R.p X] [PerfectLocal R.p G.arr]
  {a : Hasse.Action s D} {L : s.Lat}

lemma honey_diff {M : s.Lat} (m : a.Margin L b) (large : 2*b+1 < R.p^D)
    (h : L.Near M) : honey a M = honey a L + L.relPic M := by
  have e₁ := (a.back_near h).relPic_add (((a.back_near h).symm.trans m.near.symm).trans h)
  have e₂ := m.near.symm.relPic_add h
  let t := (R.p:ℚ)^D
  have gt : (1:ℚ) < t := by unfold t; exact_mod_cast (show 1 < R.p^D by omega)
  let c := t/(t-1)
  have prod : c * (t-1) = t := div_mul_cancel₀ _ (sub_pos.mpr gt).ne'
  let x := (a.back L).relPic (a.back M)
  have e : t • x = L.relPic M := by
    simp only [t,x]
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact a.relPic_back h
  have f : (a.back M).relPic M = (a.back L).relPic L + (t-1) • x := by
    rw [sub_smul, e, one_smul, ← add_sub_assoc, e₂]
    exact (eq_sub_iff_add_eq').mpr e₁
  rw [honey,honey,f,smul_add,← mul_smul,prod,e]

variable [FlagAPI] [PowersAPI]

lemma nectar (m : a.Margin L b) (large : 2*b+1 < R.p^D) : Nonempty (Nectar a L b) := by
  refine ⟨{
    sig := m.stratum
    stable := fun t => m.mem_locus.mp ((m.stable_locus _ t).mpr (m.mem_locus.mpr rfl))
    closed := fun _ => m.isClosed_stratum (isLowerSet_Iic _)
    reads := fun x σ => by rw [m.hasSig_iff]; simp [m.mem_locus]
    transport := fun x y h => m.mem_locus.mp ((m.locus_field _).mpr
      ((flags.arrow (m.point x) h).mpr ((m.locus_field y).mp (m.mem_locus.mpr rfl))))
    pour := ?_
  }⟩
  intro σ hmax d hd M pow eq
  obtain ⟨u⟩ := PowersAPI.powers m (by omega) σ (by
    intro τ h
    exact Set.eq_empty_iff_forall_notMem.mpr (fun x hx =>
      h.not_ge (by rw [← m.mem_locus.mp hx]; exact hmax x))) (M 1) d
      (by positivity) (by rw [← eq,Nat.cast_smul_eq_nsmul]; rfl)
  obtain ⟨i⟩ := (ELine.cls_eq_iff ((M 1).pow u.m) (M u.m)).mp (by
    rw [pow,ELine.cls_pow]; simp)
  let j := (EQC.forget G).mapIso i
  refine ⟨u.m,u.pos,u.sec.map j.hom, EQC.Inv.map u.inv i.hom,
    (u.sec.nonvanishing_map_iso j).trans (u.locus.trans (Set.ext (fun _ => m.mem_locus))), ?_⟩
  intro A _ x hx
  have c : Cost (fun w => A.val (A.ι w)) :=
    ⟨fun h => A.val_nonneg (mt A.ι_eq_zero.mp h), fun h k => by
      rw [A.ι_mul,A.val_mul (mt A.ι_eq_zero.mp h) (mt A.ι_eq_zero.mp k)]⟩
  obtain ⟨t,price⟩ := u.price large x (m.mem_locus.mpr hx) _ c
  obtain ⟨e⟩ := QC.Line.Frame.nonempty (M u.m).val x
  refine ⟨t,?_⟩
  rw [Notch.price_eq _ _ _ e]
  have h : A.val (A.ι (e.coeff ((u.sec.map j.hom).eval x))) =
      (u.m:ℝ) * (d:ℝ) * t.budget.normal := by
    exact_mod_cast price (e.transport j.symm)
  change _ = ((u.m:ℝ)*d)⁻¹ * A.val (A.ι (e.coeff ((u.sec.map j.hom).eval x)))
  have := u.pos
  rw [h,inv_mul_cancel_left₀ (by positivity)]

public theorem pollen (R : Roster) [RelPicAPI R.p R.k] : Pollen R where
  nectar := nectar
  diff := honey_diff

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor
