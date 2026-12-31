module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shaft
import OAI.NumberTheory.Langlands.LatticeModifications.Maximal
import OAI.NumberTheory.Langlands.PressureBook

/-!
# Recovering pressure on an exact ray

We use exactness of the radial profile to identify displacements
by their jet inclusions or by their intersections with jet flags.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Set Snapshot

variable {C : Ac} [Abel C] [EMeasured C] {X : C} {a : Shutter X}


lemma Snapshot.lower_le_iff {x y z : Snapshot a} (hx : x ≤ z) (hy : y ≤ z) (u) :
    lower u x ≤ lower u y ↔ x ≤ y ⊔ z.film u := by
  rw [← val_le, ← val_le, val_lower, val_lower, val_sup, val_film, Mor.push_le_iff, Mor.pull_push,
    inf_comm, ← sup_inf_assoc_of_le _ (val_le.mpr hy), le_inf_iff,
    and_iff_left (val_le.mpr hx)]

lemma Shaft.contains_of_jet {S : Shaft a} {D : ℝ → Beam (Snapshot a)} {b t : ℝ}
    (h : S.Jet D b) (ht : 0 < t) : S.Holds (D t (t*b)) :=
  h.contains ⟨_, ht, rfl⟩

lemma Shaft.Colimit.le_win {S T : Shaft a} {s} (hs : S.Colimit s)
    (h : ∀ x ∈ s, T.Holds x) (u) : S.win u ≤ T.win u := by
  apply le_by_gap
  intro ε he
  obtain ⟨x, hx, he⟩ := hs.approx u ε he
  exact ⟨_, h x hx u, he.le⟩

lemma Shaft.Colimit.unique {S T : Shaft a} {s} (hs : S.Colimit s) (ht : T.Colimit s) : S = T := by
  have ew : S.win = T.win :=
    funext fun u => le_antisymm
      (hs.le_win (fun _ hx => ht.contains hx) u) (ht.le_win (fun _ hx => hs.contains hx) u)
  have er : S.rate = T.rate := by
    have e := S.length zero_le_one
    rw [ew, T.length zero_le_one, one_mul, one_mul] at e
    exact e.symm
  cases S; cases T; cases ew; cases er; rfl

/-- Sharp radial law, all costs and scales on a given ray. -/
structure RadialLaw (D : ℝ → Beam (Snapshot a)) (rate : ℝ → ℝ) : Prop where
  origin {t} : 0 < t → D t 0 = ⊥
  radial {s t} : 0 < s → s ≤ t → ∀ b, D s (s*b) ≤ D t (t*b)
  sharp {t} : 0 < t → ∀ h r, (TailLE (D t h) ⊥ r ↔ rate (h / t) ≤ r)

namespace RadialLaw

variable {D : ℝ → Beam (Snapshot a)} {rate : ℝ → ℝ} (law : RadialLaw D rate)
  {t : ℝ}
include law

lemma growth (ht : 0 < t) {h k : ℝ} (e : h ≤ k) :
    (k - h) * rate (h / t) ≤ rk (D t k) - rk (D t h) := by
  rcases e.eq_or_lt with rfl | e
  · simp
  have hpos := sub_pos.mpr e
  rw [mul_comm, ← le_div_iff₀ hpos, ← law.sharp ht]
  have htail := TailLE_of_lower (D t k) ⊥ hpos
  rwa [clip, (D t).lowers _ hpos.le, sub_sub_cancel, gap_bot, gap_bot] at htail

lemma killed (ht : 0 < t) {h : ℝ} (hh : 0 ≤ h) :
    lower h (D t h) = ⊥ := by rw [(D t).lowers _ hh, sub_self, law.origin ht]

variable [ELengthComplete C]

lemma exists_jet (c : ℝ) : ∃ S, Shaft.Jet S D c := by
  apply Shaft.exists_jet law.radial (r := rate c)
  intro t ht
  rw [law.sharp ht, mul_div_cancel_left₀ _ ht.ne']


/-- Jets on the ray. -/
def jet (c : ℝ) : Shaft a := (law.exists_jet c).choose

lemma isJet (c : ℝ) : (law.jet c).Jet D c := (law.exists_jet c).choose_spec

lemma rate_jet (c : ℝ) : (law.jet c).rate = rate c := by
  apply le_antisymm
  · apply (law.isJet c).rate_le
    rintro _ ⟨t, ht : 0 < t, rfl⟩
    rw [law.sharp ht, mul_div_cancel_left₀ _ ht.ne']
  · have e := (Shaft.contains_of_jet (law.isJet c) one_pos).tail
    rwa [one_mul, law.sharp one_pos, div_one] at e

lemma holds (c : ℝ) (ht : 0 < t) {h} (hh : h ≤ t*c) : (law.jet c).Holds (D t h) :=
  (Shaft.contains_of_jet (law.isJet c) ht).mono ((D t).mono hh)

lemma below (ht : 0 < t) {b : ℝ} (hb : 0 ≤ b) : D t b ≤ (law.jet (b/t)).win b :=
  (law.holds _ ht (by rw [mul_div_cancel₀ _ ht.ne'])).le (law.killed ht hb)

lemma win_mono {c c' h h'} (hc : c ≤ c') (hh : h ≤ h') :
    (law.jet c).win h ≤ (law.jet c').win h' := by
  apply le_trans ((law.jet c).mono hh)
  apply (law.isJet c).le_win
  rintro _ ⟨t, ht : 0 < t, rfl⟩
  exact law.holds _ ht (mul_le_mul_of_nonneg_left hc ht.le)

lemma maximal {h b} {x : Snapshot a} (ht : 0 < t) (hh : 0 ≤ h) (e : h ≤ b)
    (start : lower (b-h) x ≤ D t h)
    (in_jets : ∀ u ∈ Icc h b, lower (b-u) x ≤ (law.jet (u/t)).win u) :
    x ≤ D t b := by
  apply le_plate_of_tailLE (r := fun u => rate (u/t)) e _ _ start
  · intro u hu
    rw [← law.rate_jet]
    exact ((law.jet _).holds_win _).tail.le (sup_le (in_jets _ hu)
      (law.below ht (hh.trans hu.1))) le_rfl
  · intro u v _ huv _
    rw [(D t).lowers _ (sub_nonneg.mpr huv), sub_sub_cancel]
  · intro u v _ huv _
    rw [gap_bot, gap_bot]
    exact law.growth ht huv

lemma within {c h b} {x : Snapshot a} (ht : 0 < t) (hh : 0 ≤ h) (e : h ≤ b)
    (hc : t*c ≤ h) (hx : (law.jet c).Holds x) :
    x ≤ D t b ↔ lower (b-h) x ≤ D t h := by
  constructor
  · intro hle
    refine (lower_mono _ hle).trans ?_
    rw [(D t).lowers _ (sub_nonneg.mpr e), sub_sub_cancel]
  intro hle
  apply law.maximal ht hh e hle
  have k : lower b x = ⊥ := by
    have i := lower_mono h hle
    rwa [← lower_add hh (sub_nonneg.mpr e), add_sub_cancel, law.killed ht hh,
      le_bot_iff] at i

  rintro u ⟨hu, hub⟩
  have cu : c ≤ u/t := by rw [le_div_iff₀ ht, mul_comm]; exact hc.trans hu
  apply le_trans _ (law.win_mono cu le_rfl)
  apply (hx.mono (lower_le ..)).le
  rwa [← lower_add (hh.trans hu) (sub_nonneg.mpr hub), add_sub_cancel]

lemma above (ht : 0 < t) {c w : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w) :
    (law.jet c).win w ≤ D t (t*c + w) := by
  rw [law.within ht (mul_nonneg ht.le hc) (le_add_of_nonneg_right hw)
    le_rfl ((law.jet c).holds_win _), add_sub_cancel_left, Shaft.killed]
  exact bot_le

lemma replace (ht : 0 < t) {c b w : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w)
    (hb : t*c + w ≤ t*b) :
    D t (t*c + w) ≤ (law.jet c).win (t*c + w) ⊔ (law.jet b).win w := by
  have hh := mul_nonneg ht.le hc
  have le : c ≤ b := (mul_le_mul_iff_right₀ ht).mp ((le_add_of_nonneg_right hw).trans hb)
  have hkill := law.killed ht (add_nonneg hh hw)
  rw [← (law.jet b).film (le_add_of_nonneg_left (a := w) hh),
    ← Snapshot.lower_le_iff ((law.holds _ ht hb).le hkill) (law.win_mono le le_rfl),
    (D _).lowers _ hw, Shaft.lowers _ hw hh, add_sub_cancel_right]
  exact (law.holds _ ht le_rfl).le (law.killed ht hh)

end RadialLaw

end OAI.NumberTheory.Langlands.LatticeModifications
