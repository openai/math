module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Normalized relaxation of degree

Common to passage from the nonstandard construction and passage through ultraproducts.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.ShaFiniteness

variable {X : Type*}

/-- The degree is obtained by taking the highest degree of any lift (or ⊥ if
none are finite-degree), and subtracting a fixed bias for normalization. -/
structure Relax (cap : X → ℝ → Prop) (d : X → WithBot ℝ) (bias : ℝ) : Prop where
  lower {x t} : cap x t → ↑(t - bias) ≤ d x
  attain {x} {t : ℝ} : d x = ↑t → cap x (t + bias)

namespace Relax

variable {cap : X → ℝ → Prop} {d : X → WithBot ℝ} {bias : ℝ}

theorem bound (h : Relax cap d bias) {x : X} {b : ℝ} (hcap : ∀ t, cap x t → t ≤ b) :
    d x ≤ ↑(b - bias) := by
  cases e : d x with
  | bot => exact bot_le
  | coe t => exact WithBot.coe_le_coe.mpr (le_sub_iff_add_le.mpr (hcap _ (h.attain e)))

variable {Y : Type*} {cap' : Y → ℝ → Prop} {d' : Y → WithBot ℝ} {bias' : ℝ}

/-- Relaxing an inequality with two inputs and two outputs, such as
the two-cut rebate. Bias cancels separately in each object. -/
theorem two (h : Relax cap d bias) (h' : Relax cap' d' bias')
    {x z : X} {y w : Y} {a b : ℝ}
    (step : ∀ {r s}, cap x r → cap' y s → ∃ t u, cap z t ∧ cap' w u ∧ r+s+a ≤ t+u+b) :
    d x + d' y + ↑a ≤ d z + d' w + ↑b := by
  cases ex : d x with
  | bot => simp
  | coe r =>
  cases ey : d' y with
  | bot => simp
  | coe s =>
  obtain ⟨t, u, hz, hw, e⟩ := step (h.attain ex) (h'.attain ey)
  refine le_trans ?_ (add_le_add_left (add_le_add (h.lower hz) (h'.lower hw)) _)
  simp only [← WithBot.coe_add, WithBot.coe_le_coe]
  linarith

variable [TopologicalSpace X]

theorem usc (h : Relax cap d bias)
    (hc : IsClosed {p : X × ℝ | cap p.1 p.2})
    (hb : ∃ t, ∀ x y, cap x y → y ≤ t)
    (r : ℝ) : IsClosed {x | ↑r ≤ d x} := by
  obtain ⟨t, ht⟩ := hb
  let K := Set.Icc (r+bias) t
  let A := {p : X × K | cap p.1 p.2}
  have ha : IsClosed A :=
    hc.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have eq : {x | ↑r ≤ d x} = Prod.fst '' A := by
    ext x
    rw [Set.mem_ofPred_eq]
    constructor
    · cases e : d x with
      | bot => simp
      | coe u =>
        intro hu
        have hy := h.attain e
        exact ⟨(x, ⟨u+bias, add_le_add_left (WithBot.coe_le_coe.mp hu) _, ht _ _ hy⟩),hy,rfl⟩
    · rintro ⟨⟨x,y⟩,hy,rfl⟩
      exact le_trans (WithBot.coe_le_coe.mpr (le_sub_iff_add_le.mpr y.prop.1)) (h.lower hy)
  rw [eq]
  exact isClosedMap_fst_of_compactSpace A ha

end Relax

namespace Relax

variable [Bot X]

def bias (cap : X → ℝ → Prop) := sSup {t | cap ⊥ t}

open Classical in
def deg (cap : X → ℝ → Prop) (x : X) : WithBot ℝ :=
  if ∃ t, cap x t then ↑(sSup {t | cap x t} - bias cap) else ⊥

variable {cap : X → ℝ → Prop}

theorem deg_bot (h : cap ⊥ 0) : deg cap ⊥ = 0 := by
  simp [deg, show ∃ t, cap ⊥ t from ⟨_,h⟩, bias]

theorem relax_deg [TopologicalSpace X]
    (hc : IsClosed {p : X × ℝ | cap p.1 p.2})
    (hb : ∃ t, ∀ x y, cap x y → y ≤ t) :
    Relax cap (deg cap) (bias cap) := by
  obtain ⟨t, ht⟩ := hb
  have bd (x) : BddAbove {r | cap x r} := ⟨t, fun _ => ht x _⟩
  constructor
  · intro x r h
    rw [deg, ite_eq_left ⟨_,h⟩, WithBot.coe_le_coe]
    exact sub_le_sub_right (le_csSup (bd x) h) _
  · intro x r h
    rw [deg] at h
    split at h
    · rename_i hne
      rw [← WithBot.coe_eq_coe.mp h, sub_add_cancel]
      have cl : IsClosed {r | cap x r} := hc.preimage (continuous_const.prodMk continuous_id')
      exact cl.csSup_mem hne (bd x)
    · cases h

end Relax

end OAI.NumberTheory.ShaFiniteness
