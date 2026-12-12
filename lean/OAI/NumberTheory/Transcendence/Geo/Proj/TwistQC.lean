module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Twist
public import OAI.NumberTheory.Transcendence.Geo.QC.Defs
import OAI.NumberTheory.Transcendence.Geo.QC.Free

/-!
# Twists are locally trivial

`LineBundle` captures exactly the sheaves of modules locally free of rank one.
Twisting preserves important local properties of modules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter Topology Function

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
variable {x : X} {M : ModSh R} {ι κ : Type*}

namespace LineBundle

theorem RegAt.smul_homRegAt {L : LineBundle R} {s : R.Raw} (hs : L.RegAt x s)
    (M : ModSh R) :
    M.HomRegAt (M.twist L) x (fun y => s y • (LinearMap.id : M y →ₗ[R y] M y)) :=
  hs.eventually.mono fun _ h _ => h.smul_twist

end LineBundle

namespace ModSh

theorem twist_locally_iso (M : ModSh R) (L : LineBundle R) (x : X) :
    ∃ f, M.HomRegAt (M.twist L) x f ∧ ∀ y, Bijective (f y) :=
  let ⟨_, h⟩ := L.exists_frame x
  ⟨_, h.smul_homRegAt M, fun y => (LineBundle.isUnit_apply _ y).smul_bijective⟩

theorem GenAt.twist (h : M.GenAt x ι) (L : LineBundle R) :
    (M.twist L).GenAt x ι :=
  let ⟨_, hf, hb⟩ := M.twist_locally_iso L x
  h.of_surjective hf (Eventually.of_forall fun y => (hb y).2)

theorem FreeAt.twist (h : M.FreeAt x ι) (L : LineBundle R) :
    (M.twist L).FreeAt x ι :=
  let ⟨_, hf, hb⟩ := M.twist_locally_iso L x
  h.of_bijective hf (Eventually.of_forall hb)

theorem PresAt.twist (h : M.PresAt x ι κ) (L : LineBundle R) :
    (M.twist L).PresAt x ι κ :=
  let ⟨_, hf, hb⟩ := M.twist_locally_iso L x
  h.of_bijective hf (Eventually.of_forall hb)

theorem QCAt.twist (h : M.QCAt x) (L : LineBundle R) :
    (M.twist L).QCAt x :=
  let ⟨_, hf, hb⟩ := M.twist_locally_iso L x
  h.of_bijective hf (Eventually.of_forall hb)

theorem QC.twist (h : M.QC) (L : LineBundle R) : (M.twist L).QC :=
  fun x => (h x).twist L

theorem FTAt.twist (h : M.FTAt x) (L : LineBundle R) :
    (M.twist L).FTAt x :=
  let ⟨_, hf, hb⟩ := M.twist_locally_iso L x
  h.of_surjective hf (Eventually.of_forall fun y => (hb y).2)

theorem FT.twist (h : M.FT) (L : LineBundle R) : (M.twist L).FT :=
  fun x => (h x).twist L

theorem FPAt.twist (h : M.FPAt x) (L : LineBundle R) :
    (M.twist L).FPAt x :=
  let ⟨_, hf, hb⟩ := M.twist_locally_iso L x
  h.of_bijective hf (Eventually.of_forall hb)

theorem FP.twist (h : M.FP) (L : LineBundle R) : (M.twist L).FP :=
  fun x => (h x).twist L

theorem VBAt.twist (h : M.VBAt x) (L : LineBundle R) :
    (M.twist L).VBAt x :=
  let ⟨_, hf, hb⟩ := M.twist_locally_iso L x
  h.of_bijective hf (Eventually.of_forall hb)

theorem VB.twist (h : M.VB) (L : LineBundle R) : (M.twist L).VB :=
  fun x => (h x).twist L

end ModSh

namespace LineBundle

theorem freeAt (L : LineBundle R) (x : X) : L.toMod.FreeAt x Unit := by
  rw [← mul_one L, toMod_mul, toMod_one]
  exact ModSh.FreeAt.twist ⟨_, univ_mem, R.freeOn_self _⟩ L

theorem vb (L : LineBundle R) : L.toMod.VB :=
  fun x => (L.freeAt x).vbAt

theorem fp (L : LineBundle R) : L.toMod.FP := L.vb.fp
theorem ft (L : LineBundle R) : L.toMod.FT := L.vb.ft
theorem qc (L : LineBundle R) : L.toMod.QC := L.vb.qc

end LineBundle

namespace ModSh

theorem FreeAt.unit (h : M.FreeAt x Unit) :
    ∃ f, R.self.HomRegAt M x f ∧ ∀ᶠ y in 𝓝 x, Bijective (f y) := by
  obtain ⟨g, hg, hb⟩ := freeAt_iff.mp h
  obtain ⟨k, hk, hkb⟩ := R.freeOn_self Set.univ
  obtain ⟨i, hi, hinv⟩ := hk.exists_inverse isOpen_univ hkb
  exact ⟨_, hg.comp (hi.homRegAt univ_mem), hb.mono fun y hy =>
    let ⟨l, r⟩ := hinv y (Set.mem_univ _)
    hy.comp ⟨r.injective, l.surjective⟩⟩

section

open LineBundle

variable (e : ∀ y, R y ≃ₗ[R y] M y)

theorem exists_unit_of_freeAt (h : M.FreeAt x Unit) :
    ∃ u : R.Rawˣ, M.RegAt x (fun y => e y (u.val y)) := by
  obtain ⟨g, hg, hb⟩ := h.unit
  let s : R.Raw := fun y => (e y).symm (g y (1 : R y))
  refine ⟨unitize s, (hg.regAt (R.regAt_one x)).congr ?_⟩
  filter_upwards [hb] with y hy
  obtain ⟨a, ha⟩ := hy.2 (e y 1)
  change R y at a
  have : IsUnit (s y) := by
    apply isUnit_iff_exists_inv'.mpr
    refine ⟨a, (e y).injective ?_⟩
    show e y (a • (e y).symm _) = _
    rw [map_smul, LinearEquiv.apply_symm_apply, ← map_smul]
    rw [show a • (1 : R y) = a from mul_one _]
    exact ha
  rw [unitize_apply this]
  exact ((e y).apply_symm_apply _).symm

theorem regAt_ofStalk_iff {u : R.Rawˣ} (hu : M.RegAt x (fun y => e y (u.val y)))
    (s : R.Raw) :
    M.RegAt x (fun y => e y (s y)) ↔ R.RegAt x (↑(u⁻¹) * s) := by
  suffices ∀ t : R.Raw, M.RegAt x (fun y => e y (t y * u.val y)) ↔ R.RegAt x t by
    rw [← this]
    change _ ↔ M.RegAt x (fun y => e y ((↑(u⁻¹) * s * u.val) y))
    rw [mul_comm _ u.val, Units.mul_inv_cancel_left]
  intro t
  have hm (t : R.Raw) (ht : R.RegAt x t) :
      M.RegAt x (fun y => e y (t y * u.val y)) :=
    (ht.smul hu).congr (Eventually.of_forall fun y => (map_smul (e y) (t y) _).symm)
  refine ⟨Sheets.regAt_reflect (f := fun y a => e y (a * u.val y)) hm ?_, hm t⟩
  exact Eventually.of_forall fun y => (e y).injective.comp (isUnit_apply u y).isRegular.right

/-- Realize any locally rank-one free module with a given basis at each stalk
as a line bundle. -/
theorem exists_lineBundle_regAt (h : ∀ x, M.FreeAt x Unit) :
    ∃ L : LineBundle R, ∀ x s, L.RegAt x s ↔ M.RegAt x (fun y => e y (s y)) := by
  let A : Atlas R :=
    { Frame x u := M.RegAt x (fun y => e y (u.val y))
      cover x := exists_unit_of_freeAt e (h x)
      eventually := fun {_ _} => Sheets.RegAt.eventually
      compat hu hv := (regAt_ofStalk_iff e hu _).mp hv }
  refine ⟨A.line, fun x s => ?_⟩
  obtain ⟨u, hu⟩ := A.cover x
  rw [(A.regAt_line hu).frame_iff, regAt_ofStalk_iff e hu]

end

theorem exists_lineBundle_iff :
    (∃ L : LineBundle R, Nonempty (L.toMod.Equiv M)) ↔ ∀ x, M.FreeAt x Unit := by
  constructor
  · rintro ⟨L, ⟨e⟩⟩ x
    exact (L.freeAt x).of_bijective (e.toHom.homRegAt x)
      (Eventually.of_forall fun y => (e y).bijective)
  · intro h
    have he (x) : Nonempty (R x ≃ₗ[R x] M x) := by
      obtain ⟨g, _, hb⟩ := (h x).unit
      exact ⟨LinearEquiv.ofBijective (g x) hb.self_of_nhds⟩
    let e := fun x => (he x).some
    obtain ⟨L, hL⟩ := exists_lineBundle_regAt e h
    exact ⟨L, ⟨{ stalk := e, good := Sheets.map_of_regAt fun x s => (hL x s).mp }⟩⟩

end ModSh

end OAI.NumberTheory.Transcendence
