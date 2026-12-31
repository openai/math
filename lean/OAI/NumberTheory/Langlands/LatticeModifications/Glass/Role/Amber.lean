module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Wax
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Winner

/-!
# Amber from a gem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

variable {X : Role U r} {b : Audio f C P v} {s t : Tint}

/-- Stone builder. -/
structure Amber (X : Role U r) (b : Audio f C P v) (s : Tint) where
  o : X.Pearls f s
  g : X.Jewelry b s o

lemma amber [U.CI] (gems : f.Gems.{u} l) (a : X.active) (s) :
    Nonempty (Amber X b s) := by
  obtain ⟨o, h⟩ := X.pearls s gems a
  obtain ⟨g⟩ := h b
  exact ⟨o, g⟩

namespace Amber

variable (d : Amber X b s) (e : Plays X.A k)

def wax (N : Plinth r.v k) : Wax X b N where
  stone i m := d.g.cap i (m.seat e)

lemma rate (h : ℝ) (hh : 0 ≤ h) (n) : CoveredRate h n ((d.wax e N).rub h) := by
  refine ⟨max 1 (2*X.factor s), le_max_left .., ?_⟩
  filter_upwards [d.g.fee hh n (show (1:ℝ) < 2 by norm_num)] with i hi m hm
  refine (hi _ (Pass.seatTier e hm)).mono le_rfl ?_
  rw [X.cash_scale b s, mul_comm _ (X.factor s), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (X.buck_pos b i).le

variable {h : ℝ}

lemma earn_here (hh : 0 ≤ h) (n) (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, On N U n fun i m =>
      Grant (v.width i * h) (v.width i) (X.dotsAt b e s h m m.pair)
        (X.cent b i) (X.buck b i) ((d.wax e N).rub h i m) δ ε := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j+1:ℝ)⁻¹ * h * X.factor s ≤ ε/2 := by
    have lim := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const h).mul_const
      (X.factor s)
    rw [zero_mul, zero_mul] at lim
    simpa only [one_div] using (lim.eventually (ge_mem_nhds (half_pos he))).exists
  obtain ⟨k, kh⟩ := d.o.count j
  let δ := (ε/2)/max 1 k
  have dp : 0 < δ := by unfold δ; positivity
  have fee : δ*k ≤ ε/2 := (mul_le_mul_of_nonneg_left (le_max_right 1 k) dp.le).trans
    (div_mul_cancel₀ _ (by positivity)).le
  obtain ⟨_, _, rate⟩ := d.rate (N := N) e h hh n
  obtain ⟨_, _, br⟩ := X.bead_rate (N := N) b e s hh
  refine ⟨δ, dp, ?_⟩
  filter_upwards [d.o.mem j, kh, rate, br, d.g.docks hh j n] with
    i mem kh rate br docks m hm
  have pos := (v.width_pos i).le
  apply Grant.array dp.le fee pos (buck_pos ..).le (rate m hm).killed
    (X.bead b e s h m m.pair) (d.o.dots j i) (fun x _ => (br m _ x).killed)
  · rw [← cent_grid, mul_comm (X.cent ..), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right kh (cent_pos ..).le
  · refine (docks _ (Pass.seatTier e hm)).trans ?_
    rw [X.cash_scale b s]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hj (mul_nonneg pos (buck_pos ..).le))
    unfold buck
    exact le_of_eq (by ring)
  · intro f hf i hi
    exact hf _ ⟨i, mem i hi, rfl⟩

lemma earns (hh : 0 ≤ h) (n) (ray) :
    Earns e s h n ray ((d.wax e N).rub h) := by
  intro ε he
  obtain ⟨δ, dp, g⟩ := d.earn_here (N := N) e hh n ε he
  refine ⟨δ, dp, ?_⟩
  filter_upwards [g] with i gi m hm f hf
  exact gi m hm f (fun a ha => hf _ (Set.mem_iUnion₂.mpr ⟨_, m.here _, ha⟩))

lemma soft {g R} (ends : f.Ends.{u} l) (ok : S.OkLie)
    (active : X.active) (w : Tempo r U N X.A a)
    (gp : 0 < g) (step : t = s + Pi.single a g)
    (rp : 0 < R) (hp : 0 < h) (short : h < R*g) (n) :
    Wraps e t h n (R • rush r v.width a) ((d.wax e N).rub h) := by
  intro ε he
  filter_upwards [via_peel d.g ends ok e active w gp step rp hp short n
    (div_pos he (X.factor_pos t))] with i hi m hm x hx d hd
  refine (hi m hm d hd x hx).trans ?_
  rw [X.mass_eq b t]
  unfold cent
  have := (X.factor_pos t).ne'
  exact le_of_eq (by field_simp)

end Amber

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
