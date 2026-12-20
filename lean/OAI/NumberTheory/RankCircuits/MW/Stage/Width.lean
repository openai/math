/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Stage.Station

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Stage
open scoped Bounds

variable {z : Station} (S : Stage z)
variable [SQ.Passage]


open Desk

theorem f_le : S.k.f ≤ z.u := by trop

/-- From STA budget. -/
theorem flow {A B : S.D.Label S.V} {f g : S.V ⟶ₕ S.V} {c}
    (h : A.a.Budget z.u B.a g c) (e : S.m * c ≤ₐ[S.r.v] 0)
    (dress : ∀ ⦃i⦄ (x : S.V.El i), B.frame (f x) = g (A.frame x)) :
    A.Flow B f := by
  rw [Label.Flow, Label.dress_eq _ _ _ _ dress]
  exact S.absorb (h.coarsen S.f_le).pole e

variable {x y : ℝˢ}

theorem arc_flow {f : S.V ⟶ₕ S.V} {c} (h : (S.k.body S.s x).Budget z.u (S.k.body S.s y) f c)
    (e : S.m * c ≤ₐ[S.r.v] 0) : (S.arc x).Flow (S.arc y) f :=
  S.flow h e (by simp [arc])

/-- Identity flow between widths (through working r at normalized scale). -/
theorem width (hx : z.u.Mod x) (hy : z.u.Mod y) (e : S.u*(x-y) ≤ₐ[S.r.v] 0) :
    (S.arc x).Flow (S.arc y) (Hom.id _) := by
  apply S.arc_flow (S.k.slot_price_width S.ok hx hy S.k.ready_coat)
  rw [S.release]
  xtrop -triggers only [e,S.unit]

theorem width_ver (hx : z.u.Mod x) (hy : z.u.Mod y) {M} (ok : z.OK M)
    (e : S.u * (x + z.ht M - y) ≤ₐ[S.r.v] 0) :
    (S.arc x).Flow (S.arc y) (z.ver S.s M) := by
  have sum : z.u.Mod (x + z.ht M) := by xtrop
  have h := S.width sum hy e
  rw [← Hom.id_comp (z.ver _ _)]
  exact h.comp (S.arc_flow (S.k.slot_ver S.ok hx sum S.k.ready_coat S.k.ready_coat
    ok (by rtrop -triggers) (fun p _ => ok.flies ..)) (by trop -triggers))

theorem arc_inverse (i : S.V.Aut) (h : (S.arc x).Flow (S.arc x) i.hom) :
    (S.arc x).Flow (S.arc x) i.symm.hom := by
  rw [Label.Flow, Label.dress_eq (S.arc x) (S.arc x) i.symm.hom i.symm.hom (by simp [arc])]
  rw [Label.Flow, Label.dress_eq (S.arc x) (S.arc x) i.hom i.hom (by simp [arc])] at h
  refine (S.D.scale_le ?_).trans h
  have H := (S.arc x).a.pole_inverse (S.arc x).a i.hom i.symm.hom (by ext; simp) (by ext; simp)
  rtrop -triggers only [H]

theorem clear_ver (hx : z.u.Mod x) (hy : z.u.Mod y) {b : z.k.K} {M}
    (cheap : z.Cheap M)
    (nz : b ≠ 0) (ok : z.OK (z.scalar b))
    (slack : S.u * z.ht (z.scalar b) ≤ₐ[S.r.v] 0)
    (whole : z.OK (b • M))
    (e : S.u * (x + z.ht (b • M) - y) ≤ₐ[S.r.v] 0) :
    (S.arc x).Flow (S.arc y) (z.ver S.s M) := by
  have c : z.Cheap (z.scalar b) := by trop only [slack,z.price_le ok]
  let i : S.V.Aut := ⟨_, z.ver_scalar_bijective S.live c nz⟩
  have h : (S.arc y).Flow (S.arc y) i.hom := S.width_ver hy hy ok (by simpa)
  have eq : i.symm.hom.comp (z.ver S.s (b • M)) = z.ver S.s M := by
    rw [z.ver_smul S.live c cheap]
    change i.symm.hom.comp (i.hom.comp _) = _
    ext; simp
  rw [← eq]
  exact (S.arc_inverse i h).comp (S.width_ver hx hy whole e)

end Stage
end OAI.NumberTheory.RankCircuits.MW
