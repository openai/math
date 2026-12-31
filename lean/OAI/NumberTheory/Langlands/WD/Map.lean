module

public import OAI.NumberTheory.Langlands.WD.Defs

/-!
# Scalar extension of Weil–Deligne pairs

Basic definitions mirroring `FRep`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k : Type} (l : Type) [Field k] [Field l] [CharZero k] [CharZero l]
  {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
  (D : WD k W)

/-- Extension of scalars in an algebra tower. -/
@[instance_reducible]
def baseChange [Algebra k l] : WD l W where
  r := D.r.baseChange l
  N := D.N.baseChange l
  nilpotent := D.nilpotent.map (Module.End.baseChangeHom k l D)
  relation g x := by
    have he : D.r.ρ g * D.N = (q W : k) ^ deg g • (D.N * D.r.ρ g) :=
      LinearMap.ext (D.relation g)
    have he' := congrArg (Module.End.baseChangeHom k l D) he
    rw [map_mul, map_smul, map_mul, ← algebraMap_smul l, map_zpow₀, map_natCast] at he'
    exact DFunLike.congr_fun he' x
  openKer := by
    apply FRep.openKer_iff_eventually.mpr
    filter_upwards [D.openKer.eventually] with g hg
    change Module.End.baseChangeHom k l D (D.r.ρ g) = 1
    rw [hg, map_one]

theorem r_baseChange [Algebra k l] : (D.baseChange l).r = D.r.baseChange l := rfl

theorem N_baseChange [Algebra k l] : (D.baseChange l).N = D.N.baseChange l := rfl

variable {l}

/-- Extension of scalars. -/
@[instance_reducible]
def map (f : k →+* l) : WD l W :=
  letI := f.toAlgebra
  D.baseChange l

theorem r_map (f : k →+* l) : (D.map f).r = D.r.map f := rfl

variable (l) in
theorem map_algebraMap [a : Algebra k l] :
    D.map (algebraMap k l) = D.baseChange l := by
  have h : (algebraMap k l).toAlgebra = a := Algebra.algebra_ext _ _ (fun _ => rfl)
  unfold map
  rw [h]

end OAI.NumberTheory.Langlands.WD
