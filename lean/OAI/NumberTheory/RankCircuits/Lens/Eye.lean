/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Finite

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA HX Growth

def NSA.Scale.eye (g G : Scale) : Obs G := ⟨min g G,min_le_right ..,1,zero_lt_one⟩

namespace HX

variable {g h G : Scale} {kx : Sig G} {C : HX G kx}

scoped notation:50 u:51 " ⊆ₐ[" g "] " v:51 => LeAt (Scale.eye g _) u v
scoped notation:50 u:51 " ≡ₐ[" g "] " v:51 => EqAt (Scale.eye g _) u v

theorem Obs.eye_vanish {x : G.R} :
    (g.eye G).Vanish x ↔ g.Tiny x.val := by
  change (min g G).Tiny x.val ↔ _
  rcases le_total g G with e|e
  · rw [min_eq_left e]
  rw [min_eq_right e]
  by_cases x0 : x = 0 <;> rtrop

variable {X : C.Obj} {U V : X.Sub}

theorem Obj.Sub.leAt_eye : U ⊆ₐ[g] V ↔ g.Tiny (U.leak V).val := by
  rw [leAt_iff_vanish, Obs.eye_vanish]

theorem LeAt.tiny (e : U ⊆ₐ[g] V) : g.Tiny (U.leak V).val := Obj.Sub.leAt_eye.mp e

theorem LeAt.weaken_eye (e : U ⊆ₐ[g] V) (hg : h ≤ g) : U ⊆ₐ[h] V := by
  rw [Obj.Sub.leAt_eye]; rtrop [e.tiny]

theorem EqAt.weaken_eye (e : U ≡ₐ[g] V) (hg : h ≤ g) : U ≡ₐ[h] V :=
  ⟨e.1.weaken_eye hg,e.2.weaken_eye hg⟩

theorem LeAt.approx_dim (e : U ⊆ₐ[g] V) : U.dim.val ≤ₐ[g.v] V.dim.val := by
  rtrop [e.tiny,U.dim_le_add_leak V]

theorem EqAt.approx_dim (e : U ≡ₐ[g] V) : U.dim.val =ₐ[g.v] V.dim.val := by
  trop [e.1.approx_dim,e.2.approx_dim]

theorem LeAt.eq_of_approx_dim (e : U ⊆ₐ[g] V)
    (d : V.dim.val ≤ₐ[g.v] U.dim.val) : U ≡ₐ[g] V := by
  refine ⟨e, Obj.Sub.leAt_eye.mpr ?_⟩
  have := e.tiny
  have := V.leak_nonneg U
  unfold Obj.Sub.leak at *
  rtrop [congrArg Obj.Sub.dim (inf_comm V U)]

end HX
end OAI.NumberTheory.RankCircuits
