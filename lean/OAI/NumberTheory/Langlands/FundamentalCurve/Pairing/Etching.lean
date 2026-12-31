module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Bridge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.EngravesMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.GlobalSections
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheafifyModule

/-! # Descent of engraved harmonic sections -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n n' : ℕ} {K K' : Kit k} {m : Metering K} {m' : Metering K'}
variable {D D' : Display k}
variable {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test} {F : Panel K (K.ord n) X.base.unop}
variable {X' : D'.Test} {F' : Panel K' (K'.ord n') X'.base.unop}
variable {A : DisplayMap D' D} {u : Route K K' n n'}

theorem Page.eq (p : Page U X F m) {v} {x y : Γₘ U.family.O}
    (hx : F.Engraves m v (x.app X)) (hy : F.Engraves m v (y.app X)) :
    x = y :=
  Γₘ.chart_injective p.reaches (p.rated.engraving hx hy)

variable [HaveOmega k] [Points.HeightAPI k] [NeZero n]

theorem Bridge.engraves [NeZero n'] (b : Bridge X F m X' F' m' A u)
    (w : m.Valid) (w' : m'.Valid)
    {V : Deco.Family D} {V' : Deco.Family D'}
    (hf : V.Mapping V' A)
    {x : Γₘ V.O} {v} (hx : F.Engraves m v (x.app X)) :
    F'.Engraves m' (u.pullV v) ((hf.gpull x).app X') := by
  obtain ⟨g,hg⟩ := b
  rw [hf.gpull_app,← x.natural g]
  have h := hx.map w w' (by rw [Category.comp_id]; exact hg)
    ((V.hom g).comp (hf X')) (u := u) (F' := F')
  rw [Deco.Hom.omap_comp] at h
  exact h

namespace Folio

variable {V : Setup D' P} {Y : D'.Test} {G : Panel K (K.ord n) Y.base.unop}
variable (h : Folio U V A Y G m)

include h

theorem harmonic {x : (U.dec (A.obj Y)).O} {v} (hx : G.Engraves m v x) :
    ∃ y : Γₘ V.family.O,
      y.app Y = (h.cmp.mapping Y).omap x ∧ G.Engraves m v (y.app Y) := by
  have w := h.large.valid
  obtain ⟨z, hz⟩ := h.descend (Q := U.family.O)
    (fun X _ => ⟨fun _ _ => Locally.eqm (X := (U.dec X).test) (isSheaf_omega k) .of_empty⟩)
    x (by
      intro _ _ _ r f g cf cg
      exact r.engraving (hx.map w w cf (U.family.hom f)) (hx.map w w cg (U.family.hom g)))
  refine ⟨Γₘ.map h.cmp.mapping.pull z, ?_⟩
  rw [Γₘ.map_app,hz]
  have a := hx.map w w (G.carries_id m) (h.cmp.mapping Y)
  rw [K.id_pullV] at a
  exact ⟨rfl,a⟩

end Folio

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
