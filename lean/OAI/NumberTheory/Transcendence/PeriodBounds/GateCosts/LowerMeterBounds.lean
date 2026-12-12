module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Perfectness
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.MeterPrices
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.LowerControls
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Separation

/-!
# Lower control and the meter
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT Filter Topology CuspComparison
open scoped Alphabet unitInterval

attribute [local instance low] Fintype.ofFinite
open Arena Panel

variable [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  {X Y Q : Type} [Alphabet X] [Alphabet Y] [Fintype Q] [DecidableEq Q] [Nonempty Q] [F.Admit Q]

variable (F) in
abbrev dues (a : F.A X) (l : ℝ) (g : X → ComplexGL Q) :=
  (lens F 0 X Q).fee (seat F a Q l) (drive F 0 g)

variable [PreservesMeans] [F.MatchedTemperature]

open Classical

lemma license_iff {a : F.A X} {l : ℝ} {g : X → ComplexGL Q} :
    License F a l g ↔ dues F a l g = 0 := by
  refine ⟨fun h => (h 0).le.antisymm dist_nonneg,
    fun h n => ⟨(liftedGateBounds ..).usable n,?_⟩⟩
  rw [Cart.fee]
  exact (congrArg (fun t => dist (t (seat F a Q l)) (seat F a Q l))
    ((liftedGateBounds F X Q g).act n)).trans_le h.le

variable (F)

lemma dues_slip [Fintype X] [DecidableEq X] (a : F.A X) (l : ℝ) (g : X → ComplexGL Q) :
    ((fabric F 0 a).pair (quantumPanel F 0 Q l)).Slip (block g) (dues F a l g) :=
  (slip_block_iff ..).mpr ⟨(liftedGateBounds ..).usable _,rfl⟩

lemma dues_run (a : F.A X) (l : ℝ) (e : X ≃ Y) (g : Y → ComplexGL Q) :
    dues F (run e a) l g = dues F a l (g ∘ e) := by
  have p := (dues_slip F a l (g ∘ e)).wire ((fabric_run F 0 e a).pair (link _))
  rw [show wire (Equiv.prodCongr e (Equiv.refl _)) (block (g ∘ e)) = block g by
    ext; simp] at p
  exact (dues_slip F (run e a) l g).unique p

lemma dues_second (a : F.A X) (b : F.A Y) (l : ℝ) (g : Y → ComplexGL Q) :
    dues F (a ⊠ b) l (fun z => g z.2) = dues F b l g := by
  have p := ((dues_slip F b l g).left (fabric F 0 a)).wire
    (((swap ..).trans (assoc ..).symm).trans ((fabric_pack ..).pair (link _)))
  apply (dues_slip F (a ⊠ b) l (fun z => g z.2)).unique
  convert p using 1
  funext
  apply congrArg
  apply Units.ext
  ext ⟨⟨x,y⟩,i⟩ ⟨⟨x',y'⟩,j⟩
  simp [ite_and,kron_apply, Matrix.one_apply]

lemma dues_first (a : F.A X) (b : F.A Y) (l : ℝ) (g : X → ComplexGL Q) :
    dues F (a ⊠ b) l (fun z => g z.1) = dues F a l g := by
  rw [← run_swap b a]
  exact (dues_run F _ _ (Equiv.prodComm Y X) _).trans (dues_second F b a l g)

variable {F}
section
omit [PreservesMeans] [F.MatchedTemperature]
variable {a : F.A X} {l : ℝ} {f g : X → ComplexGL Q}

lemma License.one : License F a l (1 : X → ComplexGL Q) := by
  intro
  rw [map_one]
  exact .one _

lemma License.mul (h : License F a l f) (k : License F a l g) : License F a l (f*g) := by
  intro n
  rw [map_mul]
  simpa only [zero_add] using (h n).mul (k n)

lemma License.inv (h : License F a l f) : License F a l f⁻¹ := by
  intro n
  rw [map_inv]
  exact (h n).inv

end

omit [PreservesMeans] [F.MatchedTemperature] in
lemma anchor_tap (n : ℕ) (l : ℝ) :
    TapUp (black F n X) (F.R.embed (F.A.anchor X l)) l := by
  rw [F.R.embed_anchor]
  exact (scale F X).beam n l

omit [F.MatchedTemperature] in
lemma anchor_license (l : ℝ) (g : X → ComplexGL Q) (h : ∀ x, Uni (g x)) :
    License F (F.A.anchor X l) l g := by
  intro n
  have t : TapUp (black F n X) _ l := anchor_tap n l
  exact (t.shows (fun _ => stackKey F n g)).test ((scale F Q).snow n l) (.refl _)
    (ceiling_uni (fun _ _ => .block (fun _ => uni_spread (fun _ => h _))))

section
variable [AddCommGroup Y] {a : F.A X} {l : ℝ}

lemma lower_row (ha : Lower l a) (f : X → Y) (g : Y → ComplexGL Q) (h : ∀ y, Uni (g y)) :
    License F (a ⊠ F.A.anchor Y l) l (fun z => g (z.2 + f z.1)) := by
  have p := dues_run F (a ⊠ F.A.anchor Y l) l (shear (-f)) (fun z => g z.2)
  rw [ha, dues_second, license_iff.mp (anchor_license l g h)] at p
  rw [license_iff]
  simpa [Function.comp_def] using p.symm

omit [AddCommGroup Y] [F.MatchedTemperature] [PreservesMeans] in
lemma lower_command (ha : Lower l a) (g : X → ComplexGL Q) (h : ∀ x, IsSpecialUnitary (g x)) :
    License F a l g := by
  intro n
  let := groupFor X
  have O := JointTest.of_prerequisites F n X
  exact (O.run _ _ _ _ _ (O.basic a l ha)).slots Q _ _ ((scale F Q).snow n l)
    (fun _ _ _ => g) (fun _ _ _ => h)

omit [AddCommGroup Y] [F.MatchedTemperature] [PreservesMeans] in
lemma lower_pairs (ha : Lower l a) (_f : X ↪ Y) (g : X × Y → ComplexGL Q) (h : ∀ z, IsSpecialUnitary (g z)) :
    License F (a ⊠ F.A.anchor Y l) l g := by
  let := Arena.Proof.calculusFacts
  exact lower_command (ha.pack (lower_anchor _ _)) g h

end

lemma lower_power {a : F.A X} {l : ℝ} (ha : Lower l a) : Power F Q a l where
  row := lower_row ha
  pairs := lower_pairs ha
  command := lower_command ha

omit [OriginalSpaceLaws] [Digit] in
theorem unitaryGateLawsOfBounds : UnitaryGateLaws where
  perfect := perfect
  pinpoint := pinpoint
  power := by intros; apply lower_power; assumption

section
variable (a : F.A X) (l : ℝ) (w : Q → ℂ)

omit [PreservesMeans] [F.MatchedTemperature] in
lemma charge_dues (p : X → Q → ℂ) :
    charge F l a p = dues F a l (fun x => note F (p x)) :=
  charge_zero_stage ..

end

variable {a : F.A X} {l : ℝ}

lemma due_conj {g : X → ComplexGL Q} (h : License F a l g) (v : X → ComplexGL Q) :
    dues F a l (g*v*g⁻¹) ≤ dues F a l v := by
  have b := (((h 0).mul (h := drive F 0 v) ⟨(liftedGateBounds ..).usable _, le_rfl⟩).mul (h 0).inv).le
  simpa only [zero_add, add_zero, ← map_inv, ←map_mul] using b

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
