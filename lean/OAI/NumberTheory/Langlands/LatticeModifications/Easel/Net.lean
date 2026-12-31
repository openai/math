module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Stretch

/-!
# Physical width bookkeeping
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


/-- Debit per pigment. There are `g` grains, each of width
`w*chip` with debit width/`w`. -/
def Pigment.debit (p : Pigment) : ℚ := p.g * p.chip

def Pigment.net (p : Pigment) : ℚ := p.foot - p.debit

namespace Scheme

variable (S : Scheme)

def width (Y : Badges) : ℚ := Y.width S.col

def debit (G : Finset Badges) : ℚ := ∑ y ∈ G, S.width y / (S.arity y).val

def net (d : Draft) (A : Tokens) : ℚ := S.width (S.base d A) - S.debit (S.dust d A)

open Finset

lemma literal_count (h : Dials) : (S.literalDust h).k + 1 = 4*h.M :=
  Nat.sub_add_cancel (by have := h.M_pos; omega)

lemma literal_foot (h : Dials) : (S.literalDust h).foot = 1 := by
  rw [Pigment.foot, ← Nat.cast_add_one, S.literal_count]
  have m : 0 < (h.M : ℚ) := Nat.cast_pos.mpr h.M_pos
  simp only [literalDust,Dials.z,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

lemma literal_debit (h : Dials) : (S.literalDust h).debit = 2 := by
  have m : 0 < (h.M : ℚ) := Nat.cast_pos.mpr h.M_pos
  simp only [literalDust,Dials.z,Pigment.debit,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

lemma old_foot (h : Dials) : (oldDust h).foot = h.beta := by simp [oldDust,Pigment.foot]

lemma old_debit (h : Dials) : (oldDust h).debit = 1 := by simp [oldDust,Pigment.debit]

variable {S}
variable {d : Draft} {T : Tray} {A B : Tokens} {t : Token}

lemma grain_color {h i} (e : i < (S.brush h t).p.g) :
    S.Color ((S.brush h t).grain i) ↔ S.tone t.addr.lane = .literal := by
  have y : (S.brush h t).grain i ∈ (S.brush h t).grains := mem_image_of_mem _ (mem_range.mpr e)
  have L {x} (k : x ∈ (S.brush h t).grain i) : x.lane = t.addr.lane :=
    Brush.lane_eq (Brush.grains_sub y k)
  constructor
  · rintro ⟨x,k,r⟩
    rwa [← L k]
  · intro r
    obtain ⟨x,k⟩ := (S.brush h t).grain_ne i
    exact ⟨x,k,by rwa [L k]⟩

lemma grain_arity {h i} (e : i < (S.brush h t).p.g) :
    S.arity ((S.brush h t).grain i) = (S.brush h t).p.w := by
  simp only [arity,grain_color e]
  cases k : t.kind with
  | dust => by_cases u : S.tone t.addr.lane = .literal <;> simp [brush,k,u,literalDust,oldDust]
  | step | mark => simp [brush,k] at e

lemma grain_debit {h i} (e : i < (S.brush h t).p.g) :
    S.width ((S.brush h t).grain i) / (S.arity ((S.brush h t).grain i)).val =
      (S.brush h t).p.chip := by
  have : S.width ((S.brush h t).grain i) = _ := Brush.grain_width (S.valid h t) i
  rw [this,grain_arity e]
  field_simp

lemma debit_eq : S.debit (S.dust d A) = ∑ t ∈ A, (S.brush (dials d) t).p.debit := by
  rw [debit,dust,sum_biUnion]
  · refine sum_congr rfl ?_
    intro t _
    rw [Brush.grains,sum_image (Brush.grain_inj _).injOn]
    have (i : ℕ) (k : i ∈ range (S.brush (dials d) t).p.g) := grain_debit (mem_range.mp k)
    rw [sum_congr rfl this]
    simp [Pigment.debit]
  · exact fun _ _ _ _ n => Brush.fresh_grains n

lemma net_eq : S.net d A = ∑ t ∈ A, (S.brush (dials d) t).p.net := by
  rw [net,width,base_width,debit_eq,← sum_sub_distrib]
  rfl

end Scheme

namespace Dials

variable (h : Dials)

/-- A bound for total upward drift per token. -/
def drift : ℚ := h.beta + h.z + thin h.n

lemma drift_pos : 0 < h.drift := add_pos (add_pos h.beta_pos h.z_pos) (thin_pos _)

lemma enlarged_lo : mesh h.n + h.beta ≤ h.enlarged := by
  have p : 0 < (h.M : ℚ) := Nat.cast_pos.mpr h.M_pos
  rw [enlarged,z, ← div_eq_mul_inv, le_div_iff₀ p, mul_comm]
  exact Nat.le_ceil _

lemma enlarged_hi : h.enlarged ≤ mesh h.n + h.beta + h.z := by
  have p : 0 < (h.M : ℚ) := Nat.cast_pos.mpr h.M_pos
  rw [enlarged,z, ← div_eq_mul_inv, div_le_iff₀ p,add_mul,inv_mul_cancel₀ p.ne',mul_comm]
  exact (Nat.ceil_lt_add_one (mul_pos (add_pos (mesh_pos _) h.beta_pos) p).le).le

end Dials

end OAI.NumberTheory.Langlands.LatticeModifications.Easel
