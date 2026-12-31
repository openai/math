module

public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Wash
public import OAI.NumberTheory.Langlands.LatticeModifications.Throne


/-!
# Joint palettes scalar-nominal

Via Dye.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade

open Supply Wall FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {g : Rise l Unit} {D : Diadem g} (k : Crown D)

/-- Any unary crown, including at an exchange. -/
theorem crown_faint (z) (f : Face) (paint : (f → ℝ) →ₗ[ℝ] (S.clock.Pigment → ℝ)) :
    Faint ((k.table z).book f paint) ((g.solo z).dial (g.solo_sound z) f paint).width := by
  intro X a x e
  rw [k.table_price z f paint X a.ok, Rise.Dye.price_def]
  exact ⟨_, add_eq_right.mpr ((congrArg X.farm.hrz e).trans (map_zero _))⟩

variable {q : l.Quake} {h : q.SoundWave} {A : Ordnance (q.form h)}
  {t : q.Table h A} {R : Legend.Patch l}

/-- Strong sense for full pigmentation. -/
theorem table_still (w : t.Worthy R) (f : Face) (paint : (f → ℝ) →ₗ[ℝ] S.clock.Pigment → ℝ) :
    Still (t.book f paint) paint := by
  intro X _ x e
  rw [w.price f paint f paint X x 0 (e.trans (map_zero _).symm), map_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Parade

