module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Carve

/-! # The high-width filter and yaws -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac

variable {F : Face}

theorem upper_iff {P : Qty → Prop} :
    (∀ᶠ w in upper F, P w) ↔ ∀ᶠ x : F → ℚ in atTop, P (F.extend x) :=
  eventually_map


theorem upper_gt (F : Face) (c : ℚ) :
    ∀ᶠ w in upper F, ∀ j ∈ F, c < w j := by
  rw [upper_iff]
  filter_upwards [eventually_ge_atTop (fun _ : F => c+1)] with x h j hj
  rw [Face.extend_apply,dite_eq_left hj]
  exact lt_of_lt_of_le (lt_add_one c) (h _)


theorem upper_supports (F : Face) : ∀ᶠ w in upper F, F.supports w :=
  upper_iff.mpr (.of_forall F.supports_extend)

theorem upper_white (F : Face) : ∀ᶠ w in upper F, F.White w := by
  filter_upwards [upper_supports F,upper_gt F 0] with w s h
  refine ⟨s,fun i => ?_,fun r hr => ?_⟩
  · by_cases hi : i ∈ F
    · exact (h _ hi).le
    · exact (s _ hi).ge
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨i.2,h _ hi⟩

theorem upper_live (u : F.Nonempty) {a y : ℚ} (ap : 0 < a) (yn : 0 ≤ y) :
    ∀ᶠ w in upper F, XP.Live F a w y := by
  obtain ⟨i,hi⟩ := u
  filter_upwards [upper_white F, upper_gt F (y/a)] with w h k
  exact ⟨h,yn,(div_le_iff₀' ap).mp ((k _ hi).le.trans
    (Finset.single_le_sum (fun j _ => h.nonneg j) hi))⟩

theorem enter_upper {w : Qty} (s : F.supports w) :
    Tendsto (fun x => w + F.extend x) atTop (upper F) := by
  intro p hp
  obtain ⟨b,t⟩ := eventually_atTop.1 (upper_iff.mp hp)
  change ∀ᶠ x in atTop, w + F.extend x ∈ p
  filter_upwards [eventually_ge_atTop (b - F.pack w)] with x h
  have e : F.extend (F.pack w + x) = w + F.extend x := by
    rw [_root_.map_add]
    congr 1
    ext i; rw [Face.extend_apply]; split; rfl; exact (s _ ‹_›).symm
  exact e ▸ t _ (sub_le_iff_le_add'.mp h)

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {b : x.Buttons} {s : ℕ → ℕ} {m : T.Records}
  {a : ℚ}

theorem below_yaw (hb : t.Backed U F a m b s)
    {y z : ℚ} (yp : 0 ≤ y) (yz : y ≤ z) :
    Below (m.station U F) ((t.duo F a m).hi z) ((t.duo F a m).hi y) := by
  obtain ⟨_,h⟩ := hb
  change ∀ᶠ w in upper F, _
  filter_upwards [upper_live h.age.nonempty h.lit.pos yp,
    upper_live h.age.nonempty h.lit.pos (yp.trans yz)] with w lo hi
  exact h.lit.pledge.rates.anti hi lo (sub_nonneg.mpr yz) false

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
