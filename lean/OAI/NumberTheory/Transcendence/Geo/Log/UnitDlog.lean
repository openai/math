module

public import OAI.NumberTheory.Transcendence.Geo.Log.FormsSh
public import OAI.NumberTheory.Transcendence.Deep.Tray.Basic
import OAI.NumberTheory.Transcendence.Deep.CDGASh.Coalgebra

/-! # Logarithmic differential of a unit

Using dlogUnit on general CDGAs, we package helper lemmas when building maps
out of the forms for the log structure of units: in a universal property
you need not prescribe `Dlog` separately as some extra generator.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace CDGA

theorem dlogUnit_eq_iff (T : CDGA) (u : T.deg0ˣ) {w : T} :
    T.dlogUnit u = w ↔ T.d u.val = u.val.val * w :=
  ⟨by rintro rfl; exact (T.unit_dlogUnit u).symm, fun h => (T.eq_dlogUnit u h.symm).symm⟩

end CDGA

namespace Diff

variable {A : Type*} [CommRing A] (D : Diff (Prelog.units A))

theorem units_Dlog (u : Aˣ) : D.Dlog u = D.of (u⁻¹).val * D.Dx u.val := by
  change _ = _ * D.Dx ((Prelog.units A).α u)
  rw [D.Dx_α u, ← mul_assoc, ← map_mul]
  change _ = D.of ((u⁻¹).val * u.val) * _
  rw [Units.inv_mul, map_one, one_mul]

theorem units_Dlog_eq_dlogUnit (u : Aˣ) :
    D.Dlog u = D.cdga.dlogUnit (Units.map D.base u) := by
  symm
  rw [CDGA.dlogUnit_eq_iff]
  change D.cdga.d (D.of u.val) = _
  rw [d_of]
  exact D.Dx_α u

@[elab_as_elim]
theorem units_forms_induction {p : D.Forms → Prop} (w : D.Forms)
    (of : ∀ x, p (D.of x)) (Dx : ∀ x, p (D.Dx x))
    (mul : ∀ x y, p x → p y → p (x*y)) (add : ∀ x y, p x → p y → p (x+y)) : p w :=
  D.forms_induction w of Dx (by intro; rw [units_Dlog]; exact mul _ _ (of _) (Dx _)) mul add

theorem units_hom_ext {T : CDGA} {φ ψ : D.cdga.Hom T}
    (of : ∀ x, φ.f (D.of x) = ψ.f (D.of x)) : φ = ψ :=
  D.hom_ext of fun x => by
    rw [D.units_Dlog x, map_mul, map_mul, ← d_of, φ.map_d, ψ.map_d, of, of]

theorem units_isMap {T : CDGA} {f : A →+* T}
    (hf : ∀ x, f x ∈ T.deg 0)
    (hc : ∀ {x}, D.const x → T.d (f x) = 0)
    (hl : ∀ {x : Aˣ}, D.logConst x → T.d (f x.val) = 0)
    (ch : ∀ {n u x du}, D.chain n u x du → T.d (f u) = ∑ i, f (du i) * T.d (f (x i))) :
    D.IsMap T f (fun u => T.dlogUnit (Units.map (T.toDeg0 f hf) u)) where
  mem := hf
  log_mem _ := T.dlogUnit_mem _
  closed _ := T.d_dlogUnit _
  log_mul x y := by rw [map_mul, T.dlogUnit_mul]
  α u := (T.unit_dlogUnit (Units.map (T.toDeg0 f hf).toMonoidHom u)).symm
  const := hc
  logConst h := by rw [CDGA.dlogUnit_eq_iff, mul_zero]; exact hl h
  chain := ch

end Diff

namespace DiffSh

variable {X Y : Site} {A : RingSh X} {f : Geom Y X} (D : DiffSh (PrelogSh.units A))

theorem map_of_units {T : CDGASh Y}
    (u : ∀ p, (D.cdga.stalk (f p)).Hom (T.stalk p))
    (of : (f.pullSheets A.sheets).Map T.sheets
      (fun p x => (u p).f ((D.stalk (f p)).of x))) :
    (f.pullSheets D.cdga.sheets).Map T.sheets (fun p => (u p).f) := by
  rw [CDGASh.map_iff_coact]
  rw [Geom.map_pull_iff_coact] at of
  intro p
  apply Diff.units_hom_ext
  intro x
  change T.sheets.coact p _ = f.gOver (fun q => (u q).f) (D.cdga.sheets.coact (f p) _)
  rw [D.map_of.coact, Geom.gOver_map]
  exact of p x

end DiffSh

end OAI.NumberTheory.Transcendence
