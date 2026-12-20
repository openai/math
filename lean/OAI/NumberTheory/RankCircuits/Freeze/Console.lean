module

public import OAI.NumberTheory.RankCircuits.Freeze.Keys
public import OAI.NumberTheory.RankCircuits.Freeze.Label
public import OAI.NumberTheory.RankCircuits.Grid.KArray
public import OAI.NumberTheory.RankCircuits.Archive.Field
public import OAI.NumberTheory.RankCircuits.Igneous.Packet
public import OAI.NumberTheory.RankCircuits.HGridArray
public import OAI.NumberTheory.RankCircuits.Grid.Array
public import OAI.NumberTheory.RankCircuits.Pas.Block.Bundle

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square


variable (E : Env)

abbrev Sensor := fixed (Keys.Button E) ⟶ᵢ GridM E
abbrev KeysPad := Pixel E ⟶ᵢ GridM E

abbrev Wave := Sensor E ⟶ᵢ (field E).K

abbrev Strings := Pixel E ⟶ᵢ fixed Z

@[internal] def console (L : Obj) : Obj :=
  ★[j := job E](Keys.Action j L)

abbrev Console (L : Obj) : Type _ := console E L

variable {E}

@[internal] def gauge (y : Strings E) (σ : (field E).Gal) : Sensor E :=
  ★[j := job E](Keys.gauge j y σ)

@[internal] def chip (q : Sensor E) : Wave E :=
  ★[j := job E](Keys.chip j q)

@[internal] def mark (c : ℕˢ) (y : Strings E) : Wave E :=
  ★[j := job E](Keys.mark j c y)

@[internal] def tilt (c : ℕˢ) (y : Strings E) (σ : (field E).Gal) (n : ℤˢ) : Wave E :=
  chip (n • gauge y σ) * mark c (n • y)

@[internal] def listen (c : ℕˢ) (v : Pixel E ⟶ᵢ ℤˢ)
    (t : GridM E ⟶ᵢ (field E).K) : Wave E :=
  ★[j := job E](Keys.listen j c v t)

@[internal] def Stringed (y : Strings E) : Prop := ∀ i, IsLabel E (y i)

@[internal] def Lit (u : Wave E) : Prop := ∀ p, u p ≠ 0

theorem labels_stringed (l : Level) : Stringed (labels E l) := labels_mem E l

theorem chip_lit (q : Sensor E) : Lit (chip q) := by
  standardize; exact Keys.chip_ne _ _

theorem stringed_main (j : Job E) (y : Dot E → Z)
    (h : ∀ i, pr (y i) ∈ E.level j.d) :
    ∀ i, pr (y i) ∈ j.main :=
  fun i => E.level_mono j.d_dvd (h i)

theorem mark_lit (c : ℕˢ) {y : Strings E} (h : Stringed y) : Lit (mark c y) := by
  standardize with h; exact Keys.mark_ne _ _ (stringed_main _ _ h)

theorem tilt_lit (c : ℕˢ) {y : Strings E} (h : Stringed y) (σ n) : Lit (tilt c y σ n) := by
  standardize with h; exact Keys.tilt_ne _ _ (stringed_main _ _ h) σ n

theorem chip_zero : chip (0 : Sensor E) = 1 := by standardize; exact Keys.chip_zero _

theorem mark_zero (c : ℕˢ) : mark c (0 : Strings E) = 1 := by standardize; exact Keys.mark_zero ..

theorem tilt_zero (c : ℕˢ) (y : Strings E) (σ) : tilt c y σ 0 = 1 := by
  standardize; exact Keys.tilt_zero ..

theorem chip_add (q s : Sensor E) : chip (q+s) = chip q * chip s := by
  standardize; exact Keys.chip_add ..

namespace Console

variable {L : Obj} {C : Obj} (A : Console E L)

@[internal] def mat (u : Wave E) : (field E).mat L L :=
  ★(Keys.mat A u)

/-- Packed broadcast: each spectator sees a different input. -/
@[internal] def cast (u : C ⟶ᵢ Wave E) :
    (field E).mat (C ×ᵢ L) (C ×ᵢ L) :=
  ★(Pas.bundle (fun c => Keys.mat A (u c)))

theorem mat_one : A.mat 1 = 1 := by
  standardize
  classical
  exact Keys.mat_one _

theorem cast_one : A.cast (1 : C ⟶ᵢ Wave E) = 1 := by
  standardize
  classical
  simp only [Pi.one_apply, Keys.mat_one, Pas.bundle_one]
  congr
  exact Subsingleton.elim ..

variable [fin : HFinite L]

theorem mat_mul (u v : Wave E) : A.mat (u*v) = A.mat u * A.mat v := by
  standardize with fin
  let := Fintype.ofFinite L
  exact Keys.mat_mul ..

theorem mat_full {u : Wave E} (h : Lit u) : NF.Full (A.mat u) := by
  standardize with fin h
  classical
  let := Fintype.ofFinite L
  have e : Keys.mat A u⁻¹ * Keys.mat A u = 1 := by
    rw [Keys.mat_comm, Keys.mat_inv_right _ _ h]
  intro x y he
  have hx := congrArg (Keys.mat A u⁻¹).mulVec he
  simpa only [Matrix.mulVec_mulVec,e,Matrix.one_mulVec] using hx

variable [few : HFinite C]

theorem cast_mul (u v : C ⟶ᵢ Wave E) :
    A.cast (u*v) = A.cast u * A.cast v := by
  standardize with fin few
  let := Fintype.ofFinite L
  let := Fintype.ofFinite C
  simp only [Pi.mul_apply,Keys.mat_mul,Pas.bundle_mul]
  congr

  exact Subsingleton.elim ..

theorem cast_comm (u v : C ⟶ᵢ Wave E) :
    A.cast u * A.cast v = A.cast v * A.cast u := by
  rw [← cast_mul, ← cast_mul, show u*v = v*u by standardize; exact mul_comm ..]

theorem cast_inv {u : C ⟶ᵢ Wave E} (h : ∀ c, Lit (u c)) :
    A.cast u⁻¹ * A.cast u = 1 := by
  rw [← cast_mul, show u⁻¹ * u = 1 by
    standardize with h; funext c p; exact inv_mul_cancel₀ (h c p), cast_one]

private theorem full_of_leftInv {k : NF} {I : Obj} [f : HFinite I]
    {A B : k.mat I I} (h : A * B = 1) : NF.Full B := by
  standardize with f h
  classical
  let := Fintype.ofFinite I
  intro x y he
  have hx := congrArg A.mulVec he
  simpa only [Matrix.mulVec_mulVec,h,Matrix.one_mulVec] using hx

theorem cast_full {u : C ⟶ᵢ Wave E} (h : ∀ c, Lit (u c)) :
    NF.Full (A.cast u) :=
  full_of_leftInv (cast_inv A h)

end Console
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
