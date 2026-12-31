module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Vault
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.FundamentalCurve.Stability
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullSampleBasic
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Strict splittings for mills

Uses horizontal compression and rationality of packet cuts.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Level
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

private theorem ker_split {C : Ac} [Abel C] {X K Q : C}
    (i : Mor K X) (r : Mor X K) (p : Mor X Q) (s : Mor Q X)
    (h : i ≫ₐ r = aid _) (h' : s ≫ₐ p = aid _)
    (t : (r ≫ₐ i) + (p ≫ₐ s) = aid _) :
    p.ker = i.range := by
  have partition (x : El X) : i (r x) + s (p x) = x := by
    simpa using congrArg (fun f : Mor X X => f x) t
  symm
  apply ExactA.range
  intro x
  constructor
  · intro e
    exact ⟨r x, by simpa [e] using partition x⟩
  · rintro ⟨k, rfl⟩
    have z := partition (i k)
    rw [← Mor.seq_apply i r, h] at z
    have y : s (p (i k)) = 0 := by simpa using z
    have v := congrArg (fun x => p x) y
    rw [← Mor.seq_apply s p, h'] at v
    simpa using v

namespace Mill

variable {L : T.Level} {q : LieQuotient T.K} {m : Mill q}

public theorem splitting_of_corners [L.CoreScores]
    {A : Profile q.G} (fit : A.mass ≤ m.w)
    {K Q : B.R.NG} {c : Corner m.wire K} {d : Corner m.wire Q}
    (h : L.WireSplit (m.kernel A) c d) :
    Nonempty (m.Splitting L A K Q) := by
  have i := (L.wireStrict_iff _).mp h.valid.i
  have r := (L.wireStrict_iff _).mp h.valid.p
  have s := (L.wireStrict_iff _).mp h.valid'.i
  have p := (L.wireStrict_iff _).mp h.valid'.p
  refine ⟨⟨c.i, c.p, d.p, d.i, ⟨fit, Wires.firmIn_of_seq i r c.ip, h.range_eq⟩,
    ⟨fit, Wires.firmOut_of_seq s p d.ip, ?_⟩, r, s, c.ip, d.ip, h.total⟩⟩
  rw [← h.range_eq]
  exact ker_split _ (B.R.ng.map c.p) _ (B.R.ng.map d.i) c.ip d.ip h.total

/-- Mill on given tape and width, choosing amplifier. -/
public abbrev fromTape {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
    (ht : (lie q).IsTape l) {w : ℝ} (hw : 0 ≤ w) (V : B.R.NG) : Mill q :=
  ⟨r, t, l, ht, w, hw, ht.tape.neutral hw, V⟩

variable [B.Valid] [T.Valid] [LevelSourceAPI] [HaveLevelContact]
  [HaveCompression] [HaveLevelScores]

/-- Splittings with rank-one amplifier. -/
public theorem splits_fromTape (le : lie q ≤ L)
    {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
    (ht : (lie q).IsTape l) {w : ℝ} (hw : 0 ≤ w)
    (S : Set (Profile q.G)) (count : S.Countable)
    (good : ∀ A ∈ S, l.Regular A ∧ A.mass ≤ w) :
    ∃ (V : B.R.NG) (W : ℝ → B.R.NG), (B.R.ofNG V).rank = 1 ∧
      (fromTape ht hw V).Splits L S W := by
  let X : B.R.NG := (ht.tape.neutral hw).inNG
  let W (u : ℝ) : B.R.NG := (ht.tape.neutral (le_max_left 0 u)).inNG
  have rkW {u} (hu : 0 ≤ u) : (B.R.ofNG (W u)).rank = t.mult * u :=
    (ht.tape.rank (le_max_left 0 u)).trans (by rw [max_eq_right hu])
  have cut (A : S) : L.WireCut (X := X) (l.kernel w A.1) :=
    ⟨(good _ A.2).1.kernel_rat ht.label ht.tape hw,
     (L.mem_iff_core _).mpr (sample_core_mono le (LevelSourceAPI.core_ker ht hw _).1)⟩
  have rkK (A : S) : B.R.rank (l.kernel w A.1).obj =
      (B.R.ofNG (W (w - A.1.mass))).rank := by
    rw [rkW (sub_nonneg.mpr (good _ A.2).2)]
    have e := ht.rankedPackets.codim w hw A.1
    rw [min_eq_right (good _ A.2).2, ht.tape.rank hw] at e
    change rk (l.kernel w A.1) = _
    linarith only [e]
  have plus (A : S) : (B.R.ofNG X).rank =
      (B.R.ofNG (W (w - A.1.mass))).rank + (B.R.ofNG (W A.1.mass)).rank := by
    rw [rkW (sub_nonneg.mpr (good _ A.2).2), rkW A.1.mass_nonneg]
    exact (ht.tape.rank hw).trans (by ring)
  let := count.to_subtype
  obtain ⟨V, hv, d⟩ := L.compress.split (fun _ : S => X) _ _ _ cut rkK plus
  refine ⟨V, fun u => W u ⊗ₒ V, hv, fun A hA => ?_⟩
  obtain ⟨_, _, c⟩ := d ⟨A, hA⟩
  exact splitting_of_corners (good _ hA).2 c

public theorem vault [HaveAtlas]
    (smooth : ∀ {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G},
      (lie q).IsTape l → ∀ A : Pattern (TimeGroup q.G), A.IsProfile → l.Regular A.toProfile) :
    L.Vault := by
  obtain ⟨atlas, hat, -⟩ := HaveAtlas.valid T
  intro q le w hw S c good
  have ht := atlas.proj_isTape (lie q)
  obtain ⟨V, W, hv, hs⟩ := splits_fromTape le ht hw _ (c.image Pattern.toProfile) (by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨smooth ht _ (good A hA).1, (good A hA).2⟩)
  refine ⟨_, _, rfl, ?_, rfl, atlas.phase q, hs⟩
  exact mul_pos ht.tape.mult_pos (show 0 < (B.R.ofNG V).rank from hv.symm ▸ zero_lt_one)

end Mill
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
