module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Equipment
public import OAI.NumberTheory.Langlands.Low.Project
public import OAI.NumberTheory.Langlands.Transverse.Amplify
import OAI.NumberTheory.Langlands.Length.WinProfile
import OAI.NumberTheory.Langlands.Length.Integral
import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Actions
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Getting strict transverse projection equipment

Use Low.Project (passive sharp projection at all windows), on strict
monomorphisms, so all the window profiles before projection are flat.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan

open CategoryTheory.Langlands
open scoped Ac

variable [GenericKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]

variable {N : Ac.{0}} [Tensor N]
variable {J : TFun N (FB C)}

open Filter
variable [Subsingleton (Eval C)]
variable [StarTensor C] [wt : WindowTensor C] [ab : Abel C.op]
include wt ab

private lemma clear {X W Y : N} (hW : Low.rank J W = 1)
    {f : Mor (X ⊗ₒ W) Y}
    (hf : Transverse.Projects (Low.rank J) f (Low.rank J Y) 0) :
    ClearUpTo ((J.mul X W).hom ≫ₐ J.map f) (Low.rank J Y) := by
  intro U g hg gu d
  rcases le_or_gt d 0 with hd | hd
  · exact fun _ _ _ => (el_win_of_nonpos _ hd _).trans (el_win_of_nonpos _ hd _).symm
  let i := g ▷ₐ J W ≫ₐ (J.mul X W).hom
  let k := (win d).map i
  let v := (win d).map (J.map f)
  have im : i.StrictMono := (hg.tensor_right _).seq (J.mul ..).hom_isIso.strictMono
  let q := ((win d).map g).range
  have eq : (Low.port J hd).cyl W q = k.range := by
    rw [Low.port_cyl]
    unfold k i
    rw [AF.map_seq, Mor.range_seq, FB.win_tensor_map, AF.map_aid,
      Mor.range_tensor, Mor.range_aid]
  have bound (t : ℝ) : (len C).profile (win d (U ⊗ₒ J W)) t ≤ Low.rank J Y := by
    rw [Length.profile_win]
    split
    · rw [← len_gen]
      change area _ ≤ _
      rw [area_tensor, show area (J W) = 1 from (len_gen _).trans hW, mul_one]
      exact gu
    · exact (len C).nonneg _
  have pe : (len C).profile (k ≫ₐ v).range.obj =
      (len C).profile (win d (U ⊗ₒ J W)) := by
    funext t
    have h := Low.profile_project J hd hW hf q t
    rw [eq] at h
    let e := (im d).iso k.range.incl_monic k.range.range_incl.symm
    rw [Mor.range_seq]
    refine h.trans ?_
    rw [← (len C).profile_iso e, min_eq_left (bound _)]
  rw [← Mor.seq_assoc]
  change (k ≫ₐ v).Monic
  apply (len_faithful C).monic_of_rk
  change len C (k ≫ₐ v).range.obj = len C (win d (U ⊗ₒ J W))
  rw [← (len C).integral_profile_total ((killed_win d (J Y)).sub _), pe,
    (len C).integral_profile_total (killed_win ..)]

variable [Abel N] [Measured N] [TensorMeasured N]

theorem equipped (hJ : Low.rank J = (len N : N → ℝ))
    (h : Transverse.Strong (len N)) : Nonempty (Equipment J) := by
  have ae (W : N) : area (J W) = len N W := (len_gen _).trans (congrFun hJ _)
  have jw (W : N) : Wired J (J W) := ⟨_, ⟨IsoA.refl _⟩⟩
  have := batteryFilter.neBot (r := (len N : N → ℝ)) (len_tUnit N) len_tObj
  refine ⟨{ supply := ?_
            fresh := map J (batteryFilter (len N))
            ne := by infer_instance
            good := ?_
            project := ?_ }⟩
  · intro a ha
    obtain ⟨Y, hY⟩ := h.all_sizes a ha
    exact ⟨_, jw Y, (ae _).trans hY⟩
  · exact eventually_map.mpr ((batteryFilter.mass _).mono fun W hW =>
      ⟨jw W, (ae _).trans hW⟩)
  · rintro U ⟨X, ⟨e⟩⟩ a ha
    obtain ⟨Y, hY⟩ := h.all_sizes a ha
    apply eventually_map.mpr
    filter_upwards [h.eventually_projects X Y, batteryFilter.mass _] with W pf hW
    obtain ⟨f, hf⟩ := pf
    have l : len N (Y ⊗ₒ W) = len N Y := by rw [len_tObj, hW, mul_one]
    refine ⟨_, e.inv ▷ₐ J W ≫ₐ (J.mul X W).hom ≫ₐ J.map f,
      (ae _).trans (l.trans hY), ?_⟩
    have pf' : Transverse.Projects (Low.rank J) f (Low.rank J (Y ⊗ₒ W)) 0 := by
      rw [hJ, l]; exact hf
    intro Z g hg le
    rw [← Mor.seq_assoc, ← wr_seq]
    exact clear (by rw [hJ, hW]) pf' (hg.seq e.inv_isIso.strictMono)
      (by rw [hJ, l, hY]; exact le)

end OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
