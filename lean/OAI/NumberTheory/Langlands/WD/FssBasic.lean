module

public import OAI.NumberTheory.Langlands.WD.Fss
public import OAI.NumberTheory.Langlands.CommonPower
public import OAI.NumberTheory.Langlands.WD.Morphism
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Frobenius semisimplification: existence, uniqueness, and morphisms
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  {A B C D : WD k W}

open Module End Function

namespace Equiv

/-- Endomorphism as unit. -/
def opUnit : D.Equiv D →* (End k D)ˣ :=
  MonoidHom.toHomUnits ⟨⟨op, rfl⟩, fun _ _ => rfl⟩

@[simp] theorem val_opUnit (e : D.Equiv D) : (opUnit e).val = e.op := rfl

theorem opUnit_injective : Injective (opUnit (D := D)) := fun _ _ h =>
  ext (LinearMap.congr_fun (congrArg Units.val h))

theorem commute_ρu (e : D.Equiv D) (g : W) :
    Commute (opUnit e) (D.r.ρu g) :=
  Units.ext (LinearMap.ext (e.intertwine g))

end Equiv

variable (D)

theorem fss_iff_semisimple : D.Fss ↔ D.r.Semisimple :=
  D.openKer.semisimple_iff.symm

theorem fss_iff {g : W} (hg : deg g ≠ 0) : D.Fss ↔ IsSemisimple (D.r.ρ g) :=
  D.fss_iff_semisimple.trans (D.openKer.semisimple_iff_of_deg_ne_zero hg)

theorem Fss.semisimple {D : WD k W} (h : D.Fss) : D.r.Semisimple := D.fss_iff_semisimple.mp h

theorem Fss.ρ {D : WD k W} (h : D.Fss) (g : W) : IsSemisimple (D.r.ρ g) :=
  h.semisimple.ρ_weil D.openKer g


theorem untwist_ρu (e : D.Equiv D) (g : W) :
    (D.untwist e).r.ρu g = D.r.ρu g * Equiv.opUnit e ^ (-deg g) := by
  rw [← map_zpow]
  exact Units.ext rfl

theorem isFrobUnipotentPart_iff (e : D.Equiv D) :
    D.IsFrobUnipotentPart e ↔ Equiv.opUnit e = Jordan.U (D.r.ρu (frob W)) := by
  unfold IsFrobUnipotentPart Fss
  rw [← Equiv.val_opUnit, ← FRep.val_ρu, untwist_ρu, deg_frob, zpow_neg, zpow_one]
  constructor
  · rintro ⟨hn, hs⟩
    exact (Jordan.U_eq _ _ (e.commute_ρu _).symm hn hs).symm
  · intro h
    rw [h, Jordan.U, mul_inv_rev, inv_inv, mul_inv_cancel_left]
    exact ⟨Jordan.unipotent_U _, Jordan.semisimple_ss _⟩

theorem unipotent_spec : D.IsFrobUnipotentPart D.unipotent := by
  let x := D.r.ρu (frob W)
  let e : D.Equiv D :=
    Equiv.ofLinear (LinearMap.GeneralLinearGroup.toLinearEquiv (Jordan.U x))
      (fun g => LinearMap.congr_fun (congrArg Units.val (D.openKer.commute_U (frob W) g).eq))
      (fun v => (Jordan.semiconj_U_of_smul D.N _ (A := x) (B := x) (D.relation (frob W)) v).symm)
  exact D.unipotent_spec_of_exists ⟨e, (D.isFrobUnipotentPart_iff e).mpr (Units.ext rfl)⟩

theorem opUnit_unipotent :
    Equiv.opUnit D.unipotent = Jordan.U (D.r.ρu (frob W)) :=
  (D.isFrobUnipotentPart_iff _).mp D.unipotent_spec

theorem unipotent_eq {e : D.Equiv D} (h : D.IsFrobUnipotentPart e) :
    D.unipotent = e :=
  Equiv.opUnit_injective (D.opUnit_unipotent.trans ((D.isFrobUnipotentPart_iff _).mp h).symm)

theorem fss_fss : D.fss.Fss := D.unipotent_spec.2

theorem U_unipotent : IsNilpotent ((D.U.toLinearMap : End k D) - 1) :=
  D.unipotent_spec.1

theorem U_apply (v : D) : D.U v = D.unipotent v := rfl

theorem U_ρu (g : W) : Jordan.U (D.r.ρu g) = Equiv.opUnit (D.unipotent ^ deg g) := by
  rw [map_zpow, opUnit_unipotent]
  exact D.openKer.U_eq g

theorem ρu_fss (g : W) : D.fss.r.ρu g = Jordan.S (D.r.ρu g) := by
  refine (D.untwist_ρu _ g).trans ?_
  rw [zpow_neg, ← map_zpow, ← U_ρu, Jordan.U,
    mul_inv_rev, inv_inv, mul_inv_cancel_left]

theorem ρ_fss (g : W) : D.fss.r.ρ g = Jordan.ss (D.r.ρ g) :=
  congrArg Units.val (D.ρu_fss g)

theorem ρ_fss_mul (g : W) :
    D.fss.r.ρ g * (D.unipotent ^ deg g).op = D.r.ρ g :=
  congrArg Units.val (show D.fss.r.ρu g * Equiv.opUnit (D.unipotent ^ deg g) = D.r.ρu g by
    rw [ρu_fss, ← U_ρu, Jordan.S_mul_U])

theorem unipotent_eq_one : D.unipotent = 1 ↔ D.Fss := by
  rw [← Equiv.opUnit_injective.eq_iff, map_one, opUnit_unipotent, Jordan.U_eq_one]
  rfl

theorem U_eq_id : D.U = Hom.id D ↔ D.Fss := by
  rw [← unipotent_eq_one]
  constructor
  · intro h
    exact Equiv.ext fun x => show D.U x = x from h ▸ rfl
  · intro h; unfold U; rw [h]; rfl

variable {D}

theorem Iso.fss_iff (e : A.Iso B) : A.Fss ↔ B.Fss := by
  rw [fss_iff_semisimple, fss_iff_semisimple]
  exact e.r.semisimple

theorem Fss.of_injective (h : B.Fss) (f : A.Hom B) (hf : Injective f) : A.Fss :=
  A.fss_iff_semisimple.mpr (h.semisimple.of_injective f.r hf)

theorem Fss.of_surjective (h : A.Fss) (f : A.Hom B) (hf : Surjective f) : B.Fss :=
  B.fss_iff_semisimple.mpr (h.semisimple.of_surjective f.r hf)

theorem Fss.fss_eq (h : D.Fss) : D.fss = D := by
  apply WD.ext D _ (fun _ => rfl)
  intro g
  exact LinearMap.congr_fun ((D.ρ_fss g).trans (Jordan.ss_eq_self.mpr (h.ρ g)))

theorem fss_eq_self : D.fss = D ↔ D.Fss :=
  ⟨fun h => h ▸ D.fss_fss, Fss.fss_eq⟩

theorem fss_iso_self : D.fss.Iso D ↔ D.Fss :=
  ⟨fun e => e.fss_iff.mp D.fss_fss, fun h => by rw [h.fss_eq]⟩

@[simp] theorem fss_idem (D : WD k W) : D.fss.fss = D.fss := D.fss_fss.fss_eq

/-- Intertwining iff intertwining after Frobenius semisimplification
and intertwining the unipotent parts. -/
theorem semiconj_iff (f : A →ₗ[k] B) :
    (∀ g, Semiconj f (A.r.ρ g) (B.r.ρ g)) ↔
    (∀ g, Semiconj f (A.fss.r.ρ g) (B.fss.r.ρ g)) ∧ Semiconj f A.U B.U := by
  constructor
  · intro h
    constructor
    · intro g
      rw [ρ_fss, ρ_fss]
      exact Jordan.semiconj_ss f (h g)
    · change Semiconj f (Equiv.opUnit A.unipotent).val (Equiv.opUnit B.unipotent).val
      rw [opUnit_unipotent, opUnit_unipotent]
      exact Jordan.semiconj_U f (h _)
  · rintro ⟨hs, hu⟩ g x
    have hz : Semiconj f (A.unipotent ^ deg g).op (B.unipotent ^ deg g).op := by
      rw [← Equiv.val_opUnit, ← Equiv.val_opUnit, map_zpow, map_zpow]
      exact Jordan.semiconj_unit_zpow f hu _
    rw [← A.ρ_fss_mul, ← B.ρ_fss_mul, mul_apply, mul_apply, hs, hz]

namespace Hom

variable (f : A.Hom B)

def fss : A.fss.Hom B.fss :=
  ofLinear f.toLinearMap ((semiconj_iff _).mp f.semiconj).1 f.map_N

theorem semiconj_U : Semiconj f A.U B.U :=
  ((semiconj_iff _).mp f.semiconj).2

@[simp] theorem fss_apply (x : A) : f.fss x = f x := rfl

theorem fss_injective : Injective (fss : A.Hom B → _) :=
  fun _ _ h => Hom.ext fun x => congrArg (fun u => u x) h

theorem fss_comp (g : B.Hom C) : (g.comp f).fss = g.fss.comp f.fss := rfl

theorem U_natural : f.comp A.U = B.U.comp f := Hom.ext f.semiconj_U

def ofFss (g : A.fss.Hom B.fss) (h : Semiconj g A.U B.U) : A.Hom B :=
  ofLinear g.toLinearMap ((semiconj_iff (A := A) (B := B) g.toLinearMap).mpr ⟨g.semiconj, h⟩) g.map_N

@[simp] theorem fss_ofFss (g : A.fss.Hom B.fss) (h) :
    (ofFss g h).fss = g := rfl

end Hom

namespace Equiv

def fss (e : A.Equiv B) : A.fss.Equiv B.fss :=
  ofLinear e.toLinearEquiv e.toHom.fss.intertwine e.map_N

@[simp] theorem fss_apply (e : A.Equiv B) (x : A) : e.fss x = e x := rfl

def ofFss (e : A.fss.Equiv B.fss) (h : Semiconj e A.U B.U) : A.Equiv B :=
  ofLinear e.toLinearEquiv (Hom.ofFss e.toHom h).intertwine e.map_N

@[simp] theorem fss_ofFss (e : A.fss.Equiv B.fss) (h) :
    (ofFss e h).fss = e := rfl

end Equiv

theorem Iso.fss (h : A.Iso B) : A.fss.Iso B.fss := by obtain ⟨e⟩ := h; exact ⟨e.fss⟩

theorem iso_iff_fss_U :
    A.Iso B ↔ ∃ e : A.fss.Equiv B.fss, Semiconj e A.U B.U :=
  ⟨fun ⟨e⟩ => ⟨e.fss, e.toHom.semiconj_U⟩, fun ⟨e, h⟩ => ⟨Equiv.ofFss e h⟩⟩

theorem shortExact_fss_iff {i : A.Hom B} {p : B.Hom C} :
    ShortExact i.fss p.fss ↔ ShortExact i p :=
  ⟨fun h => ⟨h.injective, h.surjective, h.exact⟩, fun h => ⟨h.injective, h.surjective, h.exact⟩⟩

theorem ShortExact.fss {i : A.Hom B} {p : B.Hom C} (h : ShortExact i p) :
    ShortExact i.fss p.fss := shortExact_fss_iff.mpr h

theorem SES.fss (h : A.SES B C) : A.fss.SES B.fss C.fss := by
  obtain ⟨_, _, h⟩ := h
  exact ⟨_, _, h.fss⟩

end OAI.NumberTheory.Langlands.WD
