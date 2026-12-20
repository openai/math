module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Move

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

def I (x : P.T) : P.Lattice :=
  (Ideal.span ({P.ι x} : Set P.F)).restrictScalars P.T

/-- Contains the ideal of x -/
def On (x : P.T) (L : P.Lattice) := P.I x ≤ L

variable {x y : P.T} {a b : P.F} {L M : P.Lattice}

lemma mem_I : a ∈ P.I x ↔ P.atX x a = 0 := by
  rw [atX_zero]; exact Ideal.mem_span_singleton

lemma I_mono (d : x ∣ y) : P.I y ≤ P.I x :=
  fun _ h => P.mem_I.mpr (P.atX_mono_zero d (P.mem_I.mp h))

lemma I_mul (a : P.F) (h : b ∈ P.I x) : a*b ∈ P.I x := by
  rw [mem_I,map_mul,P.mem_I.mp h,mul_zero]

lemma I_shift (u : P.Fˣ) (x : P.T) : u ◉ P.I x = P.I x := by
  have le (t : P.Fˣ) : t ◉ P.I x ≤ P.I x := shift_le.mpr (fun _ h => P.I_mul _ h)
  exact le_antisymm (le _) <|
    (shift_le_shift u⁻¹).mp (by rw [shift_inv]; exact le _)

/-- Thicken by an ideal -/
lemma mem_pad : a ∈ L ⊔ P.I x ↔ ∃ b ∈ L, P.atX x a = P.atX x b := by
  constructor
  · rintro h
    obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨b,hb, by rw [map_add,P.mem_I.mp hc,add_zero]⟩
  · rintro ⟨b,hb,e⟩
    have h : a-b ∈ P.I x := by rw [mem_I,map_sub,e,sub_self]
    exact Submodule.mem_sup.mpr ⟨b,hb,a-b,h,add_sub_cancel ..⟩

namespace On
variable {P}

lemma mono (h : P.On x L) (l : L ≤ M) : P.On x M := le_trans h l

lemma enlarge (h : P.On x L) (d : x ∣ y) : P.On y L :=
  (P.I_mono d).trans h

lemma inf (h : P.On x L) (k : P.On x M) : P.On x (L ⊓ M) := le_inf h k

lemma shift (h : P.On x L) (u : P.Fˣ) : P.On x (u ◉ L) := by
  unfold On
  rw [← P.I_shift u]
  exact shift_mono _ h

lemma of_zero (h : P.On x L) (e : P.atX x a = 0) : a ∈ L :=
  h (P.mem_I.mpr e)

lemma of_eq (h : P.On x L) (e : P.atX x a = P.atX x b) (k : b ∈ L) : a ∈ L := by
  have v : a ∈ L ⊔ P.I x := P.mem_pad.mpr ⟨_,k,e⟩
  rwa [sup_eq_left.mpr h] at v

lemma scale_le (h : P.On x M) (e : P.atX x a = P.atX x b) (k : b ⊡ L ≤ M) : a ⊡ L ≤ M :=
  WPrism.scale_le.mpr fun t ht =>
    h.of_eq (by rw [map_mul,map_mul,e]) (k (in_scale b ht))

end On

lemma On.scale_box {P : WPrism v J} {x : P.T} {L : P.Lattice}
    (h : P.On x L) {u : P.Fˣ} {a b : P.T} (e : a ∈ box x b) (bu : (u:P.F) = P.ι b) :
    P.ι a ⊡ L ≤ u ◉ L := by
  obtain ⟨i,j,rfl⟩ := mem_box.mp e
  apply (h.shift u).scale_le (b := (u:P.F) * P.ι j)
  · simp [bu,P.atX_self]
  · rw [scale_mul,unit_scale]
    exact shift_mono _ (scale_ι _ _)

end OAI.NumberTheory.RankCircuits.WPrism
