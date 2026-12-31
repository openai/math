module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Cartridge
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rim.Direct
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Mic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gaussian

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

/-!
# Loading a cartridge

Passage from surface winding estimates to a supply of
approximants, uniformly for the tame parameters in the
cartridge specification.
-/

open GaloisReciprocity Tiles Rim Angular ProbabilityTheory _root_.MeasureTheory

namespace Cartridge

open Analysis.Langlands

variable [PeriodRings] {ℓ : ℕ} [Fact ℓ.Prime]
  {X : Input ℓ} {m : ℕ} (c : Cartridge X m)

def tailCost : ℝ :=
  Real.sqrt (1 + ∫ z : ℝ, z ^ 4 ∂(gaussianReal 0 1))

omit [PeriodRings] in
private theorem mild_gaussian {K S} {F : Surface K S} {Y : Shape K}
    {s : Side} {H : GField} {π : K.G →ₜ* H.G}
    {A} {M : H.G → S.Flag A} {x : (F.slot Y).Flag A}
    (hf : F.SlotLaw)
    (h : Displays F s π Set.univ M x)
    (hn : ∀ b, (M b).law = gaussianReal 0 1) :
    Mild x (∫ z : ℝ, z ^ 4 ∂(gaussianReal 0 1)) :=
  h.mild hf (.of_forall fun _ _ => trivial) (fun b _ => hn b) (by
    simpa only [id_eq, Real.norm_eq_abs, (by decide : Even (4:ℕ)).pow_abs] using
      (memLp_id_gaussianReal' (μ := 0) (v := 1) (4 : ℕ) (by simp)).integrable_norm_pow') le_rfl

/-- Surface, label and projection inputs. -/
structure Load (cost eng : ℝ) (π : c.L.K.G →ₜ* (X.ρ.level m).G) : Prop where
  eq : c.proj = π.toMonoidHom
  works : c.L.Works
  climate : c.C.Valid
  surj : Function.Surjective π
  all : c.L.D.H = ⊤
  good (p : Nat.Primes) : c.L.K.good p ↔ p ∈ X.good
  frob {p} (hp : p ∈ X.good) : IsConj ((X.ρ.level m).proj (fr p)) (π (c.L.K.frob p))
  label (s : Side) (b : Band) (i : (c.pix s b).pane)
      (z : c.L.K.Z) (hz : ((c.pix s b).shape i).thick z ≠ 0) :
    c.label s b i = π z.2
  mesh : Energy.MeshBudget c.L.K.energy (fun _ => ()) 0 eng
  rim : Law c.L.F c.C.mic X.ρ ⊥ π cost

namespace Load

variable {c} {cost eng : ℝ} {π : c.L.K.G →ₜ* (X.ρ.level m).G}
  (h : c.Load cost eng π)

include h

theorem energy (s : Side) {b : Band} (hb : b.Good) :
    (b.shape c.L.D s).Regular ∧
    (b.shape c.L.D s).energy ≤ (8*eng) * b.w⁻¹^2 * b.vol s := by
  rw [show 8*eng = 4*eng*(0+2) by ring]
  apply (Ribbon.home c.L.D).energy_sq hb s _ h.mesh
  simp [Ribbon.home, h.all]

theorem displays (s : Side) (b : Band) {D E : Alphabet}
    (r : (X.ρ.level m).G → Port E D) :
    Displays c.L.F s π Set.univ (fun g => c.C.mic.mark (r g).piece) (c.marker s b r) := by
  apply displays_of_partition h.works.sound.toSlotLaw (c.pix s b).partition (c.wire s b)
  · exact fun i => .of_forall fun z hz => by
      unfold wire
      rw [h.label s b i z hz]
      cases s <;> rfl
  · intro i
    rw [c.C.mic_mark, Port.piece_port, one_div]
    exact (c.pix s b).proj_paint h.works.sound.toSlotLaw _ i

open Lab

theorem proxy_marker {Q : ℝ} (hm : 0 < m) (hc : 0 ≤ cost) (hQ : 0 ≤ Q)
    (s : Side) {b : Band} (hb : b.Good)
    (D E : ALab finiteKit) (r : (X.ρ.level m).G → Port E.lab D.lab)
    (hD : ∀ x : D, ℓ^m • x = 0) (hE : ∀ x : E, ℓ^m • x = 0) (hne : 1 < Nat.card E)
    (hr : Winding.IsReading X.ρ m (X.ρ.level m) Set.univ D E (fun g => (r g).piece))
    (hd : Real.log (Nat.card D) ≤ Q * Real.log (Nat.card E))
    {T : ℝ} (hT : 1 ≤ T) :
    Proxy (c.L.fee s b) (c.marker s b r) T⁻¹ T
      ((4*cost*(4+Q) + 8*eng) * (T/b.w)^2 * b.vol s) := by
  let R := Ribbon.home c.L.D
  have hf := R.flat hb s π Set.univ (by simp [R, Ribbon.home, h.all])
  obtain ⟨hg,he⟩ := h.energy s hb
  have ht := zero_lt_one.trans_le hT
  have hp := h.rim.bound s hg (coset_univ _) _ (by rw [hb.stamp_len]; linarith [hb.ws])
    (R.depth_pos hb) hf m hm D E _ hD hE hne hr (h.displays s b r) (inv_pos.mpr ht) ht.le
  refine (proxy h.works.sound.toSlotLaw hg (by positivity) hp).mono ?_
  rw [add_mul, add_mul]
  apply add_le_add
  · apply R.budget_le hb s hc _ hQ hT
    exact (div_le_iff₀ (Real.log_pos (by exact_mod_cast hne))).mpr hd
  · refine (mul_le_mul_of_nonneg_left he ht.le).trans ?_
    have := h.mesh.C_nonneg
    have := hb.vol_pos s
    calc
      _ ≤ T^2 * ((8*eng) * b.w⁻¹^2 * b.vol s) := by
        gcongr
        nlinarith
      _ = _ := by ring


theorem valid {Q k : ℝ}
    (hm : 0 < m) (hc : 0 ≤ cost) (hQ : 0 ≤ Q)
    (hk : 1 ≤ k) (hp : 4*cost*(4+Q) + 8*eng ≤ k) (ht : tailCost ≤ k)
    (hl : c.L.threshold ≤ k)
    (pixels : ∀ s {b : Band}, b.Good →
      (∀ i, ((c.pix s b).shape i).Regular) ∧
      ∑ i, ((c.pix s b).shape i).energy ≤ k * ((m+1)/b.w)^2 * b.vol s) :
    c.Valid Q k 2 where
  works := h.works
  climate := h.climate
  surj := by rw [h.eq]; exact h.surj
  all := h.all
  threshold := hl
  good := h.good
  frob ha := by rw [h.eq]; exact h.frob ha
  label s {_} _ i z hz := by rw [h.eq]; exact h.label s _ i z hz
  regular s {_} hb := (h.energy s hb).1
  energy s {_} hb := (h.energy s hb).2.trans (mul_le_mul_of_nonneg_right (by
    gcongr
    exact le_trans (le_add_of_nonneg_left (by positivity)) hp) (hb.vol_pos s).le)
  regPixel s {_} hb := (pixels s hb).1
  energyPixel s {_} hb := (pixels s hb).2
  approx s {b} hb D E r hD hE hne hd hr {T} hT := by
    have hp' := h.proxy_marker hm hc hQ s hb D E r hD hE hne hr hd hT
    have hv := hb.vol_pos s
    have hw := hb.wp
    have htp := zero_lt_one.trans_le hT
    obtain ⟨y,hy,hf,hd⟩ := hp'.near htp
      (mild_gaussian h.works.sound.toSlotLaw (h.displays s b r) (fun _ => by
        rw [c.C.mic_mark, Port.piece_port, h.climate.law_tag]
        have hp : 0 < Real.log (Nat.card E.lab) :=
          Real.log_pos (by exact_mod_cast hne)
        rw [one_div, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne', Real.toNNReal_one]))
    refine ⟨y,T,htp.le, ?_,hy,hf.trans (EReal.coe_le_coe (by gcongr)),hd.trans ?_⟩
    · calc
        T ≤ 1 * T^2 := by nlinarith
        _ ≤ _ := by
          gcongr
          exact (le_div_iff₀ hw).mpr (mul_le_of_le_one_right htp.le hb.w_one)
    · rw [inv_pow, ← one_div, ← add_div, Real.sqrt_div' _ (by positivity),
        Real.sqrt_sq htp.le]
      exact div_le_div_of_nonneg_right ht htp.le

end Load
end Cartridge
end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
