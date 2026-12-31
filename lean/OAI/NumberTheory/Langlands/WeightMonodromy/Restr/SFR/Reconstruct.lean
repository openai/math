module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Grain
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Rank
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Core.CoreRules
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Store.Core
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Shape
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.Win.WinLaw

/-!
Reconstruct the surface from stationary grains.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

section

variable {A Y : Type} [Fintype A] {C : Ac} [Abel C] [Measured C]
  {P : Slabs C A} {s : Site A Y} {g : ∀ H, Grain Y (P.slab H)}
  {Q : Jets Y P}

namespace Core
variable (R : Core s g Q)
include R

theorem interpolation {ι : Type} [Fintype ι] {H} (hH : 0 ≤ H) {w} (hw : 0 ≤ w)
    (J : ι → Band Y) (hJ : ∀ i, s.Fits (J i)) (hs : s.Sheet J)
    {a b} (hab : a ≤ b) :
    (len C).rk (bipro.desc fun i => (Q.emit H w (J i)).seg a b) =
      s.n * (b-a) * min H (∑ i, mass w (J i)) := by
  rw [Length.rk, range_desc]
  simp only [fun i => R.range hw (hJ i) hH]
  exact (R.store.grain hH).sheet hw J hJ hs hab

variable [Finite Y]

theorem partition {ι : Type} [Fintype ι] {w K} (hw : 0 ≤ w) (hK : s.Fits K)
    (J : ι → Band Y) (h : Finset.univ.sup J = K)
    (disj : Pairwise fun i j => Disjoint (J i) (J j)) (a b : ℝ) :
    (bipro.desc fun i => (Q.send w (J i) w K).seg a b).IsIso := by
  have le (i) : J i ≤ K := (Finset.le_sup (Finset.mem_univ i)).trans h.le
  let d := bipro.desc fun i => (Q.send w (J i) w K).seg a b
  have rk : (len C).rk d = len C (Q.jet w K a b) := by
    apply Length.rk_epic
    apply Mor.epic_iff_range.mpr
    apply (R.emit_monic hw hK le_rfl a b).push_injective
    have b0 := (R.rep hw hK).nonneg
    rw [range_desc, push_finset, Mor.push_top, R.range hw hK b0]
    simp only [fun i => R.send_push hw le_rfl (le i) hK b0]
    exact (R.store.grain b0).cover hw hK J h a b
  have faith : (len C).Faithful := Measured.faithful
  refine faith.isIso_iff.mpr ⟨rk.trans ?_, rk⟩
  rw [Length.apply_bipro, (R.rep hw hK).law.len_all]
  simp only [fun i => (R.rep hw (hK.down (le i))).law.len_all a b, ← Finset.mul_sum]
  rw [← mass_cover J disj, h]

theorem law [Nonempty Y] : Q.Law s where
  jet hw hJ := (R.rep hw hJ).law
  monic := R.monic
  send_emit := R.send
  send_self := R.send_self
  send_trans := R.send_trans
  partition := R.partition
  interpolation := R.interpolation
  emit_monic := R.emit_monic
  collision1 := R.collision1
  collision2 := R.collision2
  T_add := R.T_add
  T_right := R.T_right
  T_emit := R.T
  T_send := R.T_send
  T_iso := R.T_iso
  s1 := R.s1
  s2 := R.s2

end Core
end

variable {C : Ac} [Abel C] [Measured C] {V A Y : Type} [Fintype V] [Fintype A]

private theorem trivial_bound (F : Surface C V A Y) (s : V → Site A Y)
    (sec : F.toSections.Law s) (jets : ∀ v, (F.jets v).Law (s v))
    {H} (hH : 0 ≤ H) {a} (hd : 0 ≤ degree s a)
    {t} (ht : 0 ≤ t) {w} (hw : 0 ≤ w) {J} (fits : ∀ v, (s v).Fits J) :
    F.rank H a id (fun _ => w) (fun _ => J) t ≤
      min (H*degree s a) (mass w J * total s t) := by
  unfold Surface.rank
  apply le_min
  · exact ((len C).rk_le_tgt _).trans (by rw [sec.box hH, max_eq_left hd])
  · apply ((len C).rk_le_src _).trans
    rw [Length.apply_bipro, total, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => by
      rw [id, ((jets v).jet hw (fits v)).len (le_add_of_nonneg_right (ht v)),
        add_sub_cancel_left]
      exact le_of_eq (by ring)

public theorem reconstruction : Reconstruction := by
  intro C _ _ V A Y _ _ _ _ _ s rd c B hb
  have sl (v) : Store (B.sl v) (s v) (B.grain v) :=
    ⟨hb.reg v, hb.sections.sl v, hb.grain v, hb.step v⟩
  choose Q R using fun v => (sl v).exists_core
  let F : Surface C V A Y := ⟨B.toSections, Q⟩
  have eq {H} (hH : 0 ≤ H) (a) {ι : Type} [Fintype ι]
      (v : ι → V) (w : ι → ℝ) (J : ι → Band Y) (t : ι → ℝ)
      (hw : 0 ≤ w) (hJ : ∀ i, (s (v i)).Fits (J i)) :
      F.rank H a v w J t = B.rank H a v w J t := by
    rw [Surface.rank_eq]
    simp only [F, Surface.test, Mor.range_seq,
      fun i => (R (v i)).range (hw i) (hJ i) hH]
    rfl
  refine ⟨F, hb.sections, fun v => (R v).law, ?_, ?_⟩
  · intro H hH ι _ v w J t hw hJ ht
    obtain ⟨r, sh, hr⟩ := hb.shape hH hw hJ ht
    exact ⟨r, sh, fun a => (eq hH a v w J t hw hJ).trans (hr a)⟩
  · intro H hH a hd t ht w hw J S M hJ
    have fit (v) := hJ.fits (hb.reg v)
    dsimp only
    refine ⟨trivial_bound F s hb.sections (fun v => (R v).law) hH hd ht hw.le fit, ?_⟩
    rw [eq hH a id _ _ t (fun _ => hw.le) fit]
    exact hb.bound hH hd ht hw hJ

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
