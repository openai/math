module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shield
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Geometry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.LambdaRules
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tests

/-!
# Stability of pole bounds and tangent ranks

Elementary manipulations for `Steady`, `Shield`, `Capped`.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter Topology
open scoped Ac ENNReal

variable {G : Ground} {A : Arena G}

namespace Scores

variable {M N : Type} {s : Scores A M} {t : Scores A N}
  {v : ℝ} {f : M} {r : ℝ} {i : M → N}

theorem Pres.steady (h : s.Pres t r i) (e : s.Steady v f) :
    t.Steady (v * r) (i f) where
  strict := h.strict e.strict
  rank := by rw [h.rank, e.rank]
  tan p := by rw [h.tan (e.strict.strictAt p), h.rank, e.tan]

theorem Pres.pole {U : Pattern G.Z} {x y}
    (h : s.Pres t r i) (e : s.Pole U x y f) :
    t.Pole U x y (i f) where
  rat := h.rat e.rat
  wandering hw := h.strictAt (e.wandering hw)
  depth χ := by
    rw [nu, h.depth _ e.rat]
    exact e.depth χ

variable [AddCommGroup M] [s.Laws]

theorem Steady.tr (h : s.Steady v f) (z) : s.Steady v (s.tr z f) where
  strict := h.strict.tr z
  rank := by rw [s.rank_tr z h.strict.rat, h.rank]
  tan p := by rw [s.tan_tr _ _ (h.strict.strictAt _), h.tan]

theorem Steady.q (h : s.Steady v f) (p d) : s.q p d f = v := by
  have e := h.strict.strictAt p
  have m : s.q p 0 f = v := by rw [← s.rank_tan e, h.tan]
  rcases le_total d 0 with hd | hd
  · rw [s.q_of_nonpos e hd, m]
  · exact le_antisymm ((s.q_le d e).trans_eq h.rank) (m ▸ s.q_mono e hd)

theorem Clear.steady (h : s.Clear f) : s.Steady (s.rank f) f where
  strict := h.strict
  rank := rfl
  tan p := by rw [s.tan_clear _ h]

end Scores

namespace Wires

variable {k : Type} [Field k] {W : Wires A k} {X Y X' Y' : W.C}

section
variable [W.Laws] {f : Mor X Y} {g : Mor Y X}

theorem firmIn_of_seq (hf : W.score.Strict f) (hg : W.score.Strict g)
    (h : f ≫ₐ g = aid X) : W.FirmIn f := by
  refine ⟨hf, le_antisymm (W.rank_le_src _) ?_, fun p =>
    le_antisymm (W.rank_le_src _) ?_⟩
  · rw [size, ← h]
    exact W.seq.rank_left _ _
  · rw [size, ← W.score.tan_clear p (W.clear_aid X),
      ← h, W.seq.tan (hf.strictAt p) (hg.strictAt p)]
    exact W.seq.rank_left _ _

theorem firmOut_of_seq (hf : W.score.Strict f) (hg : W.score.Strict g)
    (h : f ≫ₐ g = aid X) : W.FirmOut g := by
  refine ⟨hg, le_antisymm (W.rank_le_tgt _) ?_, fun p =>
    le_antisymm (W.rank_le_tgt _) ?_⟩
  · rw [size, ← h]
    exact W.seq.rank_right _ _
  · rw [size, ← W.score.tan_clear p (W.clear_aid X),
      ← h, W.seq.tan (hf.strictAt p) (hg.strictAt p)]
    exact W.seq.rank_right _ _


theorem FirmIn.whisker (h : W.FirmIn f) (V : W.C) (hv : 0 < W.size V) :
    W.FirmIn (f ▷ₐ V) := by
  unfold FirmIn
  rw [W.size_tensor]
  exact (W.whisker V hv).steady h

theorem FirmIn.post (h : W.FirmIn f) {e : IsoA Y Y'} (he : W.score.Clear e.hom) :
    W.FirmIn (f ≫ₐ e.hom) := by
  unfold FirmIn
  simpa only [mul_one] using (W.post _ he).steady h

theorem FirmIn.pre (h : W.FirmIn f) {e : IsoA X' X} (he : W.score.Clear e.hom) :
    W.FirmIn (e.hom ≫ₐ f) := by
  unfold FirmIn
  rw [W.size_iso e]
  simpa only [mul_one] using (W.pre _ he).steady h

theorem FirmOut.whisker (h : W.FirmOut f) (V : W.C) (hv : 0 < W.size V) :
    W.FirmOut (f ▷ₐ V) := by
  unfold FirmOut
  rw [W.size_tensor]
  exact (W.whisker V hv).steady h

theorem FirmOut.post (h : W.FirmOut f) {e : IsoA Y Y'} (he : W.score.Clear e.hom) :
    W.FirmOut (f ≫ₐ e.hom) := by
  unfold FirmOut
  rw [← W.size_iso e]
  simpa only [mul_one] using (W.post _ he).steady h

theorem FirmOut.pre (h : W.FirmOut f) {e : IsoA X' X} (he : W.score.Clear e.hom) :
    W.FirmOut (e.hom ≫ₐ f) := by
  unfold FirmOut
  simpa only [mul_one] using (W.pre _ he).steady h


end

namespace Shield

variable {U : Pattern G.Z} {d : G.Z → G.Z → Mor X Y}

theorem shift (h : W.Shield U d) (u v) :
    W.Shield (U.shift u v) (fun x y => d (u * x) (v * y)) := by
  intro x y hx
  obtain ⟨e, he, p⟩ := h (u * x) (v * y) ((U.nonneg _).eq_or_lt.resolve_right
    (by rw [← U.pos_shift, hx]; simp)).symm
  refine ⟨e, he, p.rat, p.wandering, fun χ => ?_⟩
  rw [Ground.D_shift]; exact p.depth χ

theorem flip [G.LambdaRules] (h : W.Shield U d) :
    W.Shield U.flip (fun x y => d y x) := by
  intro x y hx
  obtain ⟨e, he, p⟩ := h y x ((U.nonneg _).eq_or_lt.resolve_right
    (by rw [← U.pos_flip, hx]; simp)).symm
  refine ⟨e, he, p.rat, p.wandering, fun χ => ?_⟩
  rw [Ground.D_flip]; exact p.depth χ

variable [W.Laws]

theorem whisker (h : W.Shield U d) (V) (hv : 0 < W.size V) :
    W.Shield U (fun x y => d x y ▷ₐ V) := by
  intro x y hx
  obtain ⟨e, he, p⟩ := h x y hx
  exact ⟨e.tensor (IsoA.refl V), congrArg (· ▷ₐ V) he, (W.whisker V hv).pole p⟩

theorem iso (h : W.Shield U d)
    {a : IsoA X' X} {b : IsoA Y Y'}
    (ha : W.score.Clear a.hom) (hb : W.score.Clear b.hom) :
    W.Shield U (fun x y => a.hom ≫ₐ d x y ≫ₐ b.hom) := by
  intro x y hx
  obtain ⟨e, he, p⟩ := h x y hx
  exact ⟨(a.trans e).trans b, by simp [he],
    (W.transport (j := a.symm) hb (W.clear_inv ha)).pole p⟩

end Shield

variable [W.Laws]

theorem cokernelLength_nonneg (χ : G.Pt) {t : ℝ} (ht : 0 ≤ t)
    {f : Mor X Y} (hf : W.score.Strict f) :
    0 ≤ W.cokernelLength χ t f :=
  mul_nonneg ht (sub_nonneg.mpr
    ((W.score.q_le _ (hf.strictAt _)).trans (W.rank_le_tgt _)))

theorem inverse_depth_iff (χ : G.Pt) {d : ℝ≥0∞} {e : IsoA X Y}
    (he : W.score.Strict e.hom) :
    -↑d ≤ W.score.nu χ e.inv ↔
      ∀ t, 0 ≤ t → d ≤ ENNReal.ofReal t →
        ∀ s, t ≤ s → W.cokernelLength χ s e.hom = W.cokernelLength χ t e.hom := by
  unfold Scores.nu cokernelLength
  rw [← W.size_iso e, ← W.rank_iso e]
  constructor
  · intro h t ht hd
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left ht] at hd
    exact ((W.inverse e).pole (he.strictAt _) ht).mp ((EReal.neg_le_neg_iff.2 hd).trans h)
  · intro h
    by_cases htop : d = ⊤
    · simp [htop]
    rw [← ENNReal.ofReal_toReal htop, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    exact
      ((W.inverse e).pole (he.strictAt _) ENNReal.toReal_nonneg).mpr
        (h d.toReal ENNReal.toReal_nonneg (ENNReal.ofReal_toReal htop).ge)


namespace Capped

variable {f : Mor X Y} {d bill : G.Pt → ℝ≥0∞}
  (h : W.Capped d bill f)
include h

theorem inversePole {U} {x y} (hd : ∀ χ, d χ ≤ G.D U x y χ)
    (hs : W.size X = W.size Y) :
    ∃ e : IsoA X Y, e.hom = f ∧ W.score.Pole U x y e.inv := by
  obtain ⟨e, rfl⟩ := W.rank_full (h.rank.trans hs.symm) h.rank
  refine ⟨e, rfl, (W.inverse e).rat h.strict.rat, fun hw => ?_, fun χ => ?_⟩
  · exact ((W.inverse e).strictAt (h.strict.strictAt _)).mpr
      ((h.wandering hw).trans h.rank.symm)
  rw [inverse_depth_iff χ h.strict]
  intro t ht hd' s hs
  rw [← ENNReal.ofReal_eq_ofReal_iff
      (cokernelLength_nonneg χ (ht.trans hs) h.strict)
      (cokernelLength_nonneg χ ht h.strict),
    h.settled _ _ _ ((hd χ).trans (hd'.trans (by gcongr))),
    h.settled _ _ _ ((hd χ).trans hd')]
  exacts [ht, ht.trans hs]

theorem reset {d' : G.Pt → ℝ≥0∞}
    (hp : ∃ e : IsoA X Y, e.hom = f ∧ ∀ χ, -↑(d' χ) ≤ W.score.nu χ e.inv) :
    W.Capped d' bill f := by
  obtain ⟨e, rfl, g⟩ := hp
  refine { h with settled := ?_ }
  intro χ t ht hd
  have k := (inverse_depth_iff _ h.strict).mp (g χ) t ht hd
  exact tendsto_nhds_unique (tendsto_const_nhds.congr'
    ((eventually_ge_atTop t).mono fun s hs => (congrArg ENNReal.ofReal (k s hs)).symm))
    (h.tends χ)

omit [W.Laws] in
theorem loosen {d' : G.Pt → ℝ≥0∞} (hle : d ≤ d') : W.Capped d' bill f :=
  { h with settled := fun χ t ht hd => h.settled χ t ht ((hle χ).trans hd) }

omit [W.Laws] in
theorem sup (χ) :
    (⨆ t, ⨆ (_ : 0 ≤ t), ENNReal.ofReal (W.cokernelLength χ t f)) = bill χ :=
  le_antisymm (iSup₂_le (h.bound χ)) (le_of_tendsto (h.tends χ)
    ((eventually_ge_atTop 0).mono fun t ht => le_iSup₂ (f :=
      fun t (_ : 0 ≤ t) => ENNReal.ofReal (W.cokernelLength χ t f)) t ht))

end Capped

end Wires
end OAI.NumberTheory.Langlands.FundamentalCurve
