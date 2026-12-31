module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps

/-!
# Slot prefixes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.SlotLaw

open _root_.MeasureTheory

variable {K : Sky} {S : Static} {F : Surface K S} (h : F.SlotLaw)
variable {A : Alphabet} {X Y Z : Shape K}

include h

theorem gc (p : Y.Starts X) :
    GaloisConnection (F.into p (A := A)) (F.crop p).cut :=
  h.into_le p

theorem into_iSup (p : Y.Starts X) {ι : Sort*} (u : ι → (F.slot Y).Cut A) :
    F.into p (⨆ i, u i) = ⨆ i, F.into p (u i) :=
  (h.gc p).l_iSup

theorem into_inf_crop (p : Y.Starts X) (u : (F.slot Y).Cut A) (v : (F.slot X).Cut A) :
    F.into p (u ⊓ (F.crop p).cut v) = F.into p u ⊓ v := by
  rw [inf_comm u, ← h.inf_into, inf_comm]

theorem eq_of_le_of_occ_eq {u v : (F.slot X).Cut A}
    (hle : u ≤ v) (heq : ∀ᵐ z ∂K.κ, F.occ u z = F.occ v z) : u = v := by
  apply h.eq_of_len hle
  rw [h.len_eq, h.len_eq]
  apply le_of_eq; symm
  exact X.side.mass_congr heq

theorem occ_into_top (p : Y.Starts X) :
    ∀ᵐ z ∂K.κ, F.occ (F.into p (⊤ : (F.slot Y).Cut A)) z = Y.thick z :=
  (h.occ_into p _).mp ((h.occ_top (X := Y)).mono fun _ hz h1 => h1.trans hz)

theorem into_top_mono (p : Z.Starts Y) (q : Y.Starts X) :
    F.into (p.trans q) (⊤ : (F.slot Z).Cut A) ≤ F.into q ⊤ := by
  rw [h.into_trans p q]
  exact h.into_mono q le_top

theorem into_top_congr (p : Y.Starts X) (q : Z.Starts X)
    (eq : ∀ᵐ z ∂K.κ, Y.thick z = Z.thick z) :
    F.into p (⊤ : (F.slot Y).Cut A) = F.into q ⊤ :=
  le_antisymm
    (h.into_top_mono (Z := Y) (eq.mono fun _ hz => hz.le) q)
    (h.into_top_mono (Z := Z) (eq.mono fun _ hz => hz.ge) p)

variable {W : Shape K}

/-- Prefix overlap. -/
theorem into_top_inf (p : Y.Starts X) (q : Z.Starts X) (r : W.Starts X)
    (meet : ∀ᵐ z ∂K.κ, W.thick z = min (Y.thick z) (Z.thick z)) :
    F.into p (⊤ : (F.slot Y).Cut A) ⊓ F.into q ⊤ = F.into r ⊤ := by
  have py : W.Starts Y := meet.mono fun _ hz => hz.le.trans (min_le_left ..)
  have pz : W.Starts Z := meet.mono fun _ hz => hz.le.trans (min_le_right ..)
  have le : F.into r (⊤ : (F.slot W).Cut A) ≤ F.into p ⊤ ⊓ F.into q ⊤ :=
    le_inf (h.into_top_mono py p) (h.into_top_mono pz q)
  symm
  apply h.eq_of_le_of_occ_eq le
  filter_upwards [h.occ_mono le,
      h.occ_mono (inf_le_left (a := F.into p (⊤ : (F.slot Y).Cut A)) (b := F.into q ⊤)),
      h.occ_mono (inf_le_right (a := F.into p (⊤ : (F.slot Y).Cut A)) (b := F.into q ⊤)),
      h.occ_into_top (A := A) p, h.occ_into_top (A := A) q, h.occ_into_top (A := A) r, meet]
    with z hle hp hq ep eq er em
  apply le_antisymm hle
  rw [er, em]
  exact le_min (hp.trans_eq ep) (hq.trans_eq eq)

/-- Base change for overlapping prefixes. -/
theorem crop_into_base (p : Y.Starts X) (q : Z.Starts X)
    (r : W.Starts Y) (s : W.Starts Z)
    (meet : ∀ᵐ z ∂K.κ, W.thick z = min (Y.thick z) (Z.thick z))
    (v : (F.slot Z).Cut A) :
    (F.crop p).cut (F.into q v) = F.into r ((F.crop s).cut v) := by
  apply h.into_inj p
  rw [h.into_crop, ← h.into_trans, h.into_trans s q, h.into_crop, h.into_inf, ← h.into_trans,
      ← h.into_top_inf p q (s.trans q) meet, inf_assoc, inf_of_le_right (h.into_mono q le_top)]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.SlotLaw
