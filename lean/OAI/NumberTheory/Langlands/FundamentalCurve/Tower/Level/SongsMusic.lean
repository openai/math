module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.PairingSongs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MelodyMusic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.NoteUnit

/-! Passing to unary alignment -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Analysis.Langlands

open ArithmeticIntersections Arith Filter _root_.Topology
open scoped CompactlySupported

open ED Forms Pairing HeckeLFunctions
attribute [local instance low] InnerProductSpace.complexToReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] {L : T.Level} [L.CompactLaws]
  {s : Finset Pitch} {p : C_c(L.CompactPt, ℝ)}

private theorem fits (hp : ∀ x, x.label ∉ s → p x = 0) :
    (L.game.xOrders L.score).Fits (L.venue s) p := by
  change _root_.tsupport p ⊆ (L.venue s : Set L.CompactPt)
  exact closure_minimal (fun x hx => by_contra fun n => hx (hp x n)) (L.venue s).isCompact.isClosed

private theorem slack (hp : ∀ x, x.label ∉ s → p x = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    L.UnarySlack (L.venue s) p (a • L.octave s) (b • L.octave s) := by
  have h (c : ℝ) (x) (hx : x.label ∉ s) : (c • L.octave s) x = 0 :=
    show c * L.octave s x = 0 by rw [(L.forte_octave s).off x hx, mul_zero]
  refine ⟨L.isOpen_venue s, fits hp, fits (h a), fits (h b),
    fun x => mul_nonneg ha (L.octave_nonneg s x), fun x hx =>
      mul_lt_mul_of_pos_right hb ((L.forte_octave s).pos x hx)⟩


private theorem small {ε : ℝ} (he : 0 < ε) (b : ℝ) :
    ∃ a : ℝ, 0 < a ∧ a ^ 2 < ε ∧ a ^ 2 + 8 * a * (a + b) < ε := by
  have h : ∀ᶠ a in 𝓝 (0:ℝ), a ^ 2 < ε ∧ a ^ 2 + 8 * a * (a + b) < ε := by
    change {a | a ^ 2 < ε} ∩ {a | a ^ 2 + 8 * a * (a+b) < ε} ∈ 𝓝 (0:ℝ)
    exact ((isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)).mem_nhds (by simpa using he)
  have g : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  exact (g.and (h.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists

variable [Division] [Points B.k] {H : Harmonic L.ground.K}
  {m : Metering (L.kit H)} {i : H →ₗᵢ[ℂ] L.height}

theorem LoopSong.sings {v : Pitch} (h : L.LoopSong v s p) (u : L.Unary H m i)
    (hv : v ∈ s) (hp : L.Forte s p) :
    L.sings m s 0 (L.tune v p) := by
  refine ⟨L.octave_nonneg s, fits (L.forte_octave s).off, fun ε he => ?_⟩
  obtain ⟨A,walk⟩ := h (ε/2) (half_pos he)
  refine u.plain (slack ?_ (half_pos he).le (half_lt_self he)) walk (half_lt_self he)
  intro x hx
  rw [tune_apply]
  change p x - L.divDeg p * L.cycleUnit v x = 0
  rw [hp.off x hx, L.cycleUnit_apply, ite_eq_right, mul_zero, sub_self]
  rintro e
  exact hx (e ▸ hv)

theorem RowSong.sings {v : Nat.Primes} {x : H} (h : L.RowSong v (i x)) (u : L.Unary H m i) :
    L.sings m {some v} ((2:ℝ) • PSquare.sq ℝ (Legs.once ℝ x)) ((2*‖x‖^2) • L.cycleUnit v) := by
  refine ⟨L.octave_nonneg _, fits (L.forte_octave _).off, fun ε he => ?_⟩
  obtain ⟨a,ha,ae,bd⟩ := small he ‖x‖
  obtain ⟨D,Dh,d,w⟩ := h (a^2) (pow_pos ha _)
  have oct : L.octave {some v} = L.cycleUnit v := Finset.sum_singleton ..
  rw [i.norm_map, note_unit, note_unit, ← oct] at w
  have f := (L.forte_octave {some v}).off
  have off (y) (hy : y.label ∉ ({some v} : Finset Pitch)) :
      ((2*‖x‖^2) • L.octave {some v}) y = 0 :=
    show (2*‖x‖^2) * L.octave {some v} y = 0 by rw [f y hy, mul_zero]
  have z := u.square (slack off (sq_nonneg _) ae) Dh w ha.le d bd
  rw [map_nsmul, Tens.single_mul] at z
  rw [two_smul, ← oct]
  rw [two_smul] at z
  exact z

theorem Songs.music [(L.game.xOrders L.score).Law]
    {v : Nat.Primes} (h : L.Songs v) (g : m.Valid)
    {e : H ≃ₗᵢ[ℂ] L.height} (u : L.Unary H m e.toLinearIsometry) :
    L.Music m := by
  refine (melody_of_dense (v := v) ?_ ?_).music g
  · refine (h.row.preimage e.toHomeomorph.isOpenMap).mono ?_
    intro x hx
    exact RowSong.sings (i := e.toLinearIsometry) (m := m) (x := x) (v := v) hx u
  · intro s hv p hp ε he
    obtain ⟨q,hq,bd,l⟩ := h.loop hv hp ε he
    exact ⟨q,bd,l.sings (m := m) (i := e.toLinearIsometry) u hv hq⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
