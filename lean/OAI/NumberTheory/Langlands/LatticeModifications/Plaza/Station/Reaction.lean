module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Reader
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Reads.Read
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Reverse

/-!
# Hearing triggers a reading (with the mask reversed)
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open DG
open scoped Ac
open ArithmeticIntersections Arith Supply Solo Pair Pair.Illum Exchange Exchange.Borealis

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable [Reamp.{0}] [Serre.Available.{0}] {I : Type}
variable [Db.Law]

open Exchange.Glacier

namespace Station

variable {U : UFrame I} (H : Station W U)

open Filter _root_.Topology Set

variable (D : Daylight S) (r : Wall.Reservoir)
  (p : H.Pulse) {c : Seal.Mode} {e : H.spool} (y : H.Y c e) (ψ : y.hall.cat → ℂ)

variable {H D r p y ψ}

private lemma beat {ε : ℝ} (pos : 0 < ε) {N : ℚ} (large : 1 / ε < N)
    {b d : ℂ} {s t : ℚ} (ns : N < s) (st : s < t) (gap : N * s < t)
    (low : H.Heard p y ψ b d s) (high : H.Heard p y ψ b d t) :
    Beat (H.P.seat.lights p.o I) U H.G H.a H.recd c y.O.root H.m ψ ε (d / H.m.factorial) := by
  have np : 0 < (N : ℝ) := lt_trans (by positivity) large
  have np' : 0 < N := by exact_mod_cast np
  have sp := np'.trans ns
  have uc : 1 < ε * (N : ℝ) := (div_lt_iff₀' pos).mp large
  have us := lt_trans uc (mul_lt_mul_of_pos_left (Rat.cast_lt.mpr ns) pos)
  have ut := lt_trans us (mul_lt_mul_of_pos_left (Rat.cast_lt.mpr st) pos)
  have diff : (s : ℝ) < ε * t := calc
    _ ≤ (ε * N) * s := le_mul_of_one_le_left (by positivity) uc.le
    _ = _ := mul_assoc ..
    _ < _ := mul_lt_mul_of_pos_left (by exact_mod_cast gap) pos
  obtain ⟨Z, ⟨f, hf⟩, e⟩ := high
  obtain ⟨X, ⟨g, hg⟩, e'⟩ := low
  refine ⟨t, sp.trans st, ut, _, ⟨Z, f, hf, rfl⟩,
    Or.inr ⟨s, sp, us, diff, _, ⟨X, g, hg, rfl⟩, ?_⟩⟩
  rw [e, e']
  ring

variable [VelocityKit.{0}]

theorem Reader.reads [HaveLocale] {Ω : Anchor.Plaque S} {L}
    (h : H.Reader D r p y ψ Ω L) :
    H.Reads D r p y ψ (-H.factor) (reverse H.P.l Ω) (fun g => L g⁻¹) := by
  constructor
  · exact h.1.comp continuous_inv.continuousOn (by rw [closure_reverse]; exact fun _ hg => hg)
  · rw [closure_reverse]
    intro g hg V hV ε hε
    let f (p : Offset S.n k × ℂ) := (p.1⁻¹, p.2)
    have hf : f ⁻¹' V ∈ 𝓝 (g⁻¹, L g⁻¹) :=
      (continuous_fst.inv.prodMk continuous_snd).continuousAt (by simpa only [inv_inv])
    obtain ⟨N, large⟩ := exists_rat_gt (1 / ε)
    obtain ⟨x, q, hc, hs, b, d, mem, s, t, n, st, gap, low, high⟩ :=
      h.2 g⁻¹ hg _ hf N
    refine ⟨x⁻¹, q, hc, by rwa [inv_inv], _, beat hε large n st gap low high, ?_⟩
    have eq : ((-H.factor * H.m.factorial : ℝ) : ℂ) * (d / H.m.factorial) =
        -(H.factor : ℂ) * d := by
      have : (H.m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero H.m
      push_cast
      field_simp
    rw [eq]
    exact mem

end Station
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
