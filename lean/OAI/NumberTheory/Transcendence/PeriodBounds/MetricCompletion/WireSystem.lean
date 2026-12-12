module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.DistanceUnits
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Policy
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.MaskSaturation
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.StageRepresentatives

/-!
# The ThermalInput wire system

Auxiliary stabilization, M limit, replicas. Mixed registers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Reel

variable (F : ThermalInput)

instance : UL.Free F.u :=
  ⟨_, tendsto_nat_floor_atTop.comp F.tendsto⟩

def ratio : ℝ := √2 / F.k

lemma ratio_pos : 0 < F.ratio := div_pos (by positivity) F.k_pos

lemma ratio_sq : F.ratio ^ 2 = 2 / F.k ^ 2 := by
  rw [ratio, div_pow, Real.sq_sqrt]; norm_num

lemma inv_unit (n : ℕ) : (F.unit n)⁻¹ = shrink n * F.ratio := by
  rw [unit, inv_div, ratio, shrink]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] [F.Policy]

abbrev sea : WireLimit (fun _ : F.J => Deck F.Bin) where
  U := F.u
  c _ := ⟨F.ratio, F.ratio_pos⟩
  X _ := MaskedCompletion F.C F.Bin

abbrev room : Reel F.sea.Reg → Type 1 := Rep F.sea.Lake

open Topology

variable {A B : Reel F.sea.Reg}

/-- The actual AdmissibleGate at j. -/
abbrev hatch {A B : F.sea.Reg} (g : A ⇝ B) (j : F.J) :
    (A.obj j).val ⇝ (B.obj j).val :=
  g.g j

/-- Portrayal in terms of the underlying Dome wires; definitional. -/
def Paint (m : ℕ) (x : ∀ j, Dome F.C F.Bin ((A.obj m).obj j).val) (p : F.room A) : Prop :=
  F.sea.RepresentsStage m x p

variable {F} {m n : ℕ} {x y : ∀ j, Dome F.C F.Bin ((A.obj m).obj j).val}
variable {p q : F.room A}

lemma Paint.portray (h : F.Paint m x p) : F.sea.RepresentsStage m x p := h

lemma paint_exists (a : A.birth ≤ m) (C : ℝ)
    (h : ∀ᶠ j in (F.u : Filter F.J), dist (x j) ((A.obj m).o j) ≤ C) :
    ∃ p : F.room A, F.Paint m x p :=
  WireLimit.portray_exists a
    ⟨F.ratio * C, h.mono fun _ e => mul_le_mul_of_nonneg_left e F.ratio_pos.le⟩

lemma Paint.dist (h : F.Paint m x p) (k : F.Paint m y q) :
    Tendsto (fun j => dist (x j) (y j) / F.unit m) F.u (𝓝 (dist p q)) := by
  simp only [div_eq_inv_mul, inv_unit]
  exact h.portray.dist k

lemma Paint.unique (h : F.Paint m x p) (k : F.Paint m x q) : p = q :=
  h.portray.unique k

lemma Paint.congr (h : F.Paint m x p) (e : ∀ᶠ j in (F.u : Filter F.J), x j = y j) :
    F.Paint m y p :=
  h.portray.congr e

lemma Paint.pack (h : F.Paint m x p)
    {y : ∀ j, Dome F.C F.Bin ((B.obj m).obj j).val} {q : F.room B}
    (k : F.Paint m y q) :
    F.Paint m (fun j => x j ⊠ y j) (p ⊠ q) :=
  h.portray.pack k.portray

lemma Paint.perform (h : F.Paint m x p)
    (a : A.birth ≤ m) (b : B.birth ≤ n) (g : A.obj m ⇝ B.obj n) :
    F.Paint n (fun j => run (F.hatch g j) (x j)) (perform a b g p) :=
  h.portray.perform a b g

lemma Paint.run (h : F.Paint m x p) (g : A ⇝ B) (b : B.birth ≤ m)
    (s : ∀ n, m ≤ n → Square (g.g n) (g.g (n+1))) :
    F.Paint m (fun j => run (F.hatch (g.g m) j) (x j)) (run g p) :=
  h.portray.run g b s

lemma Paint.emit {x : ∀ j, Dome F.C F.Bin (((A ◇ A).obj m).obj j).val}
    {p : F.room (A ◇ A)} (h : F.Paint m x p) (a : A.birth ≤ m) :
    F.Paint (m+1) (fun j => Wiring.run (F.hatch (A.next a) j) (x j)) (emit a p) :=
  h.portray.emit a

lemma Paint.tick (h : F.Paint m x p) (a : A.birth ≤ m) :
    F.Paint (m+1) (fun j => Wiring.run (F.hatch (A.next a) j) (x j ⊠ x j)) p :=
  h.portray.tick a

open scoped unitInterval in
lemma Paint.chord (h : F.Paint m x p) (k : F.Paint m y q)
    {s : F.J → I} {t : I} (ht : Tendsto s F.u (𝓝 t)) :
    F.Paint m (fun j => chord (x j) (y j) (s j)) (chord p q t) :=
  h.portray.chord k ht

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
