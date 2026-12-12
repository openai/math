module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Flag
public import OAI.NumberTheory.Transcendence.Groups.RSys.Gen

/-!
# The shadow representation

For flag-stable operators, `shadow` is the induced action on the
measurement space V (dual of the T-block). Outside that case we
return a default.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Matrix Groups

variable {U F T R S : Type}
  [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
  [Fintype T] [DecidableEq T] [CommRing R] [CommRing S]

open Classical in
/-- Action on the shadow. -/
def shadow (A : GL (U ⊕ F ⊕ T) R) : GL T R :=
  if h : IsFlag A.val then glDual h.tgl else 1

namespace IsFlag

variable {A B : GL (U ⊕ F ⊕ T) R}

theorem shadow_eq (h : IsFlag A.val) : shadow A = glDual h.tgl :=
  dite_eq_left h

theorem dual_shadow (h : IsFlag A.val) : (glDual (shadow A)).val = tblock A.val := by
  rw [h.shadow_eq, glDual_glDual, tgl_val]

theorem shadow_val (h : IsFlag A.val) :
    (shadow A).val = (tblock A⁻¹.val)ᵀ := by
  rw [h.shadow_eq, glDual_val, tgl_inv_val]

theorem shadow_inv_val (h : IsFlag A.val) :
    (shadow A)⁻¹.val = (tblock A.val)ᵀ := by
  rw [h.shadow_eq]
  change _ = h.tgl.valᵀ
  rfl

theorem shadow_mul (h : IsFlag A.val) (k : IsFlag B.val) :
    shadow (A * B) = shadow A * shadow B := by
  rw [(h.gl_mul k).shadow_eq, h.shadow_eq, k.shadow_eq, tgl_mul, map_mul]

theorem shadow_inv (h : IsFlag A.val) : shadow A⁻¹ = (shadow A)⁻¹ := by
  rw [h.gl_inv.shadow_eq, h.shadow_eq, tgl_inv, map_inv]

theorem shadow_map (h : IsFlag A.val) (f : R →+* S) :
    shadow (GeneralLinearGroup.map f A) = GeneralLinearGroup.map f (shadow A) := by
  rw [(h.gl_map f).shadow_eq, h.shadow_eq, h.tgl_map]
  rfl

end IsFlag

lemma shadow_one : shadow (1 : GL (U ⊕ F ⊕ T) R) = 1 := by
  rw [IsFlag.gl_one.shadow_eq, IsFlag.tgl_one, map_one]

theorem IsGood.shadow_eq {A : GL (U ⊕ F ⊕ T) R} {b b' : Matrix F F R}
    {s : R} {t : GL T R} (h : IsGood A.val b b' s t.val) :
    shadow A = glDual t := by
  rw [h.flag.shadow_eq, show h.flag.tgl = t from Units.ext h.t_eq]

variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
  (X : RSys K I (U ⊕ F ⊕ T))

/-- Shadow system of X. -/
def shadowSys : RSys K I T where
  P := shadow X.P
  T i := shadow (X.T i)

theorem shadowSys_P : (shadowSys X).P = shadow X.P := rfl

theorem shadowSys_T (i : I) : (shadowSys X).T i = shadow (X.T i) := rfl

structure Casts : Prop where
  P : IsFlag X.P.val
  T (i : I) : IsFlag (X.T i).val

theorem shadowSys_jump (h : IsFlag X.P.val) (σ : GalC) :
    (shadowSys X).jump σ = shadow (X.jump σ) := by
  simp only [RSys.jump, shadowSys_P]
  change _ = shadow (X.P⁻¹ * GeneralLinearGroup.map (σ : ℂ →+* ℂ) X.P)
  rw [h.gl_inv.shadow_mul (h.gl_map _), h.shadow_map, h.shadow_inv]
  rfl

theorem shadowSys_gen (h : IsFlag X.P.val) (i : RSys.Gen K I) :
    (shadowSys X).gen i = shadow (X.gen i) := by
  cases i
  · rfl
  · exact shadowSys_jump X h _

variable {X}

theorem shadowSys_reads {Y : RSys L J (U ⊕ F ⊕ T)} {r : RSys.Gen K I → J}
    (hr : RSys.Reads r Y X) (hp : IsFlag X.P.val) :
    RSys.Reads r (shadowSys Y) (shadowSys X) where
  read i := by rw [shadowSys_gen X hp, shadowSys_T, hr.read]

theorem Casts.of_reads {Y : RSys L J (U ⊕ F ⊕ T)} {r : RSys.Gen K I → J}
    (hy : Casts Y) (hr : RSys.Reads r Y X) (hp : IsFlag X.P.val) :
    Casts X :=
  ⟨hp, fun i => hr.inl i ▸ hy.T _⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M
