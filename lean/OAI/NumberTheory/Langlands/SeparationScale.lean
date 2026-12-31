module

public import OAI.NumberTheory.Langlands.SeparatingFlags
public import OAI.NumberTheory.Langlands.ArrayScale
import OAI.NumberTheory.Langlands.RankHom.NormalizedMap

/-!
# Transport of separation along length-preserving exact functors

No density required. The same witnesses at the same tolerance suffice,
allowing use in arguments on common thresholds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {C D : Ac} [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]
  {f : AF C D}

namespace AF.Scales

variable {E : C} {I : Type*} [Finite I] {r : ℝ}
  (h : f.Scales r) (hr : 0 < r) (F : Score (Sb (copies I E)))

include hr

@[simp] theorem array_nd2 (G : Score (Sb (copies I E))) :
    (h.array F).nd2 (h.array G) = F.nd2 G :=
  (h.arrayHom I E).nd2_mapScore (by simpa) ..

@[simp] theorem array_switch : (h.array F).switch = F.switch := by
  rw [Score.switch, ← array_replicate, ← array_tile, h.array_nd2 hr, Score.switch]

variable [QLinear C] [QLinear D]

@[simp] theorem array_disp (p : SepReq I) : p.disp (h.array F) = p.disp F := by
  rw [SepReq.disp, ← array_replicate, ← array_act, h.array_nd2 hr, SepReq.disp]

end AF.Scales

variable [QLinear C] [QLinear D] {n : ℕ} {ε δ : ℝ}

theorem SepAt.map (hs : SepAt C n ε) (h : f.Scales 1) : SepAt D n ε := by
  intro s hs₁ hs₂
  obtain ⟨E, F, hl, hr, hw, hd⟩ := hs s hs₁ hs₂
  refine ⟨f E, h.array F, by simpa [h.len_mul] using hl,
    hr.mapScore (h.arrayHom (Fin n) E), ?_, ?_⟩
  · rwa [h.array_switch zero_lt_one]
  · intro p hp
    rw [h.array_disp zero_lt_one]
    exact hd p hp

theorem Separating.map (hs : Separating C) (h : f.Scales 1) : Separating D :=
  fun ε hε => (hs ε hε).mono fun _ ht => ht.map h

theorem SepAt.mono (h : SepAt C n ε) (hle : ε ≤ δ) : SepAt C n δ := by
  intro s hs₁ hs₂
  obtain ⟨E, F, hl, hr, hw, hd⟩ := h s hs₁ hs₂
  exact ⟨E, F, hl, hr, hw, fun p hp => (hd p hp).trans (by gcongr)⟩

end OAI.NumberTheory.Langlands
