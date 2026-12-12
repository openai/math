module

public import OAI.NumberTheory.Transcendence.Curves.Taylor.Disk
public import OAI.NumberTheory.Transcendence.Curves.Cover.FrameDefs
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.RR.K

open Curves

open Real Arith

/-- The two field costs. -/
def FieldBound (F : Subfield qbar) (B : ℝ) : Prop :=
  ∃ _ : NumberField F, log (Module.finrank ℚ F) ≤ B ∧
    log (NumberField.rootDiscr F) ≤ B

lemma FieldBound.mono {F : Subfield qbar} {B B' : ℝ}
    (h : FieldBound F B) (le : B ≤ B') : FieldBound F B' := by
  obtain ⟨n, h, h'⟩ := h
  exact ⟨n, h.trans le, h'.trans le⟩

open PowerSeries

variable {k : Type} [Field k] {L : Line k} (Y : Cover L)

/-- Triviality of idempotents. -/
def Cohesive : Prop :=
  ∀ x : Y, IsIdempotentElem x → x = 0 ∨ x = 1

abbrev Deck := Y ≃ₐ[L.R] Y

/-- Exhibiting many automorphisms suffices; needn't prove an exact count. -/
def Rich (r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Finite I) (f : I → Deck Y),
    Function.Injective f ∧ Y.deg ≤ r * Nat.card I

variable [Algebra k qbar] (a b : k)

local notation "ι" => algebraMap k qbar

abbrev Sheets := Y.Fiber ι (ι a)

/-- Field cost bound on all subfields of a field large enough to split all specified sheets. -/
def FieldClaim (B : ℝ) : Prop :=
  ∃ F : Subfield qbar,
    (∀ x, ι x ∈ F) ∧
    (∀ c ∈ ({a, b} : Set k), ∀ y : Sheets Y c, ∀ x, y.val x ∈ F) ∧
    (∀ E ≤ F, FieldBound E B)

/-- Uniform pole bound parameter; no dependence on sheet degree. -/
def twist (L : Line k) : ℕ := 16 * (L.d.natDegree + 1)

/-- Taylor series of scalar polynomial at a center. -/
def scal (D : Polynomial k) : PowerSeries qbar :=
  Polynomial.taylor (ι a) (D.map ι)

@[simp] lemma constantCoeff_scal (D : Polynomial k) :
    constantCoeff (scal a D) = ι (D.eval a) := by simp [scal, Polynomial.aeval_algebraMap_apply]

/-- Growth for one factor. -/
structure Controlled (B : ℝ) (cost : Emb qbar → ℝ) (x : Y) : Prop where
  pole : x ∈ Y.W (twist L)
  growth (σ : k →+* ℂ) (p : Y.Pt σ) :
    ‖p x‖ ≤ exp B * (max 1 ‖Y.z p‖) ^ (twist L)
  jets (v : Emb qbar) (c) (hc : c ∈ ({a, b} : Set k)) (p : Sheets Y c) (i : ℕ) :
    v.abv (coeff i (Y.taylor p.val x)) ≤ exp (((i : ℝ) + 1) * cost v)
  uniform {p : ℕ} [Fact p.Prime] (v : qbar →+* ℂ_[p])
    (h : Rich (Y.tensor qbar) 1) (hp : ¬ p ∣ Y.deg)
    (c : k) (hc : ‖v (ι c)‖ ≤ 1)
    (hd : ∀ z, ‖z - v (ι c)‖ < 1 → L.d.eval₂ (v.comp ι) z ≠ 0)
    (y : Sheets Y c) (i : ℕ) :
    ‖v (coeff i (Y.taylor y.val x))‖ ≤ exp B

open scoped Classical

/-- The factorized kernel. -/
structure Packet (B : ℝ) where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  count : (Fintype.card I : ℝ) ≤ exp B
  f : I → Y
  g : I → Y
  D : Polynomial k
  normed : D.eval a = 1
  diagonal {Ω : Type} [Field Ω] (σ : k →+* Ω)
    (z : Ω) (y y' : Y.Fiber σ z) :
    (∑ i, y.val (f i) * y'.val (g i)) = if y = y' then D.eval₂ σ z else 0
  series (c : k) (y y' : Sheets Y c) :
    (∑ i, Y.taylor y.val (f i) * Y.taylor y'.val (g i)) =
      if y = y' then scal c D else 0
  cost : Emb qbar → ℝ
  budget : Emb.Budget cost B
  bound v : cost v ≤ B
  left i : Controlled Y a b B cost (f i)
  right i : Controlled Y a b B cost (g i)
  scalar (v : Emb qbar) (c : k) (hc : c ∈ ({a, b} : Set k)) (i : ℕ) :
    v.abv (coeff i (scal c D)) ≤ exp (((i : ℝ) + 1) * cost v)
  inverse (v : Emb qbar) (i : ℕ) :
    v.abv (coeff i ((scal a D)⁻¹)) ≤ exp (((i : ℝ) + 1) * cost v)

attribute [instance] Packet.finite Packet.nonempty

/-- Assembly interface. -/
class Kit : Prop where
  spec {k : Type} [Field k] [NumberField k] [Algebra k qbar]
    (L : Line k) (a b : k) (ha : L.d.eval a ≠ 0) (hb : L.d.eval b ≠ 0) (r : ℕ) :
    ∃ C : ℕ,
      ∀ Y : Cover L, Cohesive (Y.tensor qbar) →
      Rich (Y.tensor qbar) r →
      (Nonempty (Y.Fiber (.id k) a) ∨ Nonempty (Y.Fiber (.id k) b)) →
      ∀ B : ℝ, (2 + log Y.deg) ^ C ≤ B →
      FieldClaim Y a b B ∧ Nonempty (Packet Y a b B)
  disk {k : Type} [Field k] [NumberField k] [Algebra k qbar] {L : Line k}
    {Y : Cover L} (hd₀ : Y.deg ≠ 0)
    (hc : Cohesive (Y.tensor qbar)) (hr : Rich (Y.tensor qbar) 1)
    {p : ℕ} [Fact p.Prime] (v : qbar →+* ℂ_[p]) (hp : ¬ p ∣ Y.deg)
    (x y : qbar) (hy : ‖v y - v x‖ < 1)
    (hd : ∀ z, ‖z - v x‖ < 1 → L.d.eval₂ (v.comp (algebraMap k qbar)) z ≠ 0) :
    Y.DiskConnected (algebraMap k qbar) v x y

end OAI.NumberTheory.Transcendence.Exponential.RR.K
