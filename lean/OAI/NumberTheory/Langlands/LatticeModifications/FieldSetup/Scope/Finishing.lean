module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Anchor
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Shoal
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Tracer
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast.Masquerade

/-!
# Outputs: neutral Afloat, aligned North
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL Tags.String Wall Gale AlgebraicGeometry.Langlands.Berk AlgebraicGeometry.Langlands.CFF

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

variable [MatchAPI] [HaveLocale] [HaveDictionary]
  [CurvesAPI] [ReadingAPI] [HarborAPI] [MotionAPI] [SpreadAPI]
  [ADLV.Connectivity] [IntegralLang p.val S.n S.Emb]

namespace Mast

theorem afloat (hs : S.Strong p) (b : l.Mast) : b.Afloat := by
  obtain ⟨a, rfl⟩ := Raft.mast_surjective b
  intro z₀
  refine ⟨a.root z₀, 1, ?_⟩
  intro C hC
  refine ⟨8*S.fund p C, ?_⟩
  intro n
  obtain ⟨m, hm, bound, play⟩ := Raft.anchor hs a.mast.masquerade (a.reefs hs) n
  refine ⟨m, ?_⟩
  intro h
  obtain ⟨L, hL, trace⟩ := a.mast.tracer (max m h)
  refine ⟨L, ?_⟩
  intro z hz u tests d hd x hx
  have hm' : m ≤ max m h := le_max_left ..
  have good : Tested u L C := ⟨1, one_pos, tests⟩
  have big := trace u good
  have test := good.weaken hL
  obtain ⟨e, he, -, base, y, close, low⟩ :=
    play u hC (test.weaken hm') (big.weaken hm') d hd x hx 1 one_pos
  have limit := (test.weaken (hm.trans hm')).bass_le_self hd hx
  refine ⟨e, he, y, (close.bounded_iff one_pos).mp (bound z),
    (a.root_synch hz).trans close, _, limit, ?_, ?_⟩
  · rwa [mul_one] at low
  · intro y' hy' spirit
    rw [← base]
    have ok := (Rig.levels S).subset hm' he
    have lift : y'.Bounded ((max m h : ℕ) : ℤ) := hy'.weaken (by omega)
    rw [big e ok _ y' ((bound z).weaken (by omega)) lift
      ((close.spirit rfl one_pos).trans spirit.symm)]
    have pos := S.fund_pos p hC
    exact le_trans (sub_le_self _ (by positivity)) (test.bass_le_self ok lift)

end Mast

namespace Rig

theorem north (hs : S.Strong p) (a : l.Rig) :
    ∃ E, (∀ k, k ≤ E k) ∧ a.North E := by
  choose N leN anch using Raft.anchor hs a.raft.mast.masquerade (a.raft.reefs hs)
  choose A leA trace using fun k => a.raft.mast.tracer (N k)
  choose B leB traceRig using a.tracer
  let E k := max (A k) (B k)
  have inc k : k ≤ E k := (leB k).trans (le_max_right ..)
  have cheap {C} (hC : 0 ≤ C) (k) {z} (u : a.U z) (hu : Tested u (E k) C)
      (d) (hd : d ∈ levels S k) (x : a.String z) (hx : x.Bounded k) (t) (pos : 0 < t) :
      Low u d x (E k) (a.center z) t (9*S.fund p C) := by
    have tests : Mast.Tested (a := a.raft.mast) u (A k) C :=
      hu.mast.weaken (le_max_left ..)
    obtain ⟨e, he, via, base, y, close, low⟩ := (anch k).2 u hC
      (tests.weaken (leA k)) (trace k u tests) d hd x hx t pos
    rw [a.root_raft] at base close
    have ge : N k ≤ E k := (leA k).trans (le_max_left ..)
    have step : Relabel u d x (E k) e :=
      ⟨(levels S).subset ge he, via, (hu.weaken (inc k)).bass_le_self hd hx, base⟩
    exact step.low_center hu pos close low (by linarith [S.fund_pos p hC]) le_rfl
  refine ⟨E, inc, ?_, ?_, ?_⟩
  · intro z C _ k u hu
    exact traceRig k u (hu.weaken (le_max_right ..))
  · intro C hC
    exact ⟨_, mul_pos (by norm_num) (S.fund_pos p hC), fun k => cheap hC k⟩
  · intro C price hC
    exact screen (mul_pos (by norm_num) (S.fund_pos p hC)) (cheap hC)

end Rig

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
