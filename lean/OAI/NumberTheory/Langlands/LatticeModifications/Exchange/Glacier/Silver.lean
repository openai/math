module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Lunar
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus.Twin

@[expose] public noncomputable section

/-!
# Silver landing for Currency

Paired transactions at the yearly station: move through the landing jointly
on pocket arrows. The bare and paid index lists come just from the shared
glint; i.e., don't depend on its extension to an orb.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier

open Emission Supply PIT Pair Illum Borealis DG Lab Euler MvPolynomial
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I} {e : Spool f U}
  {F : Face} {m : f.records I} {c : Seal.Mode}
  {wide : Qty → Prop} {x : Bare e F m c wide}

variable {pose : Qty → ℚ → Prop} {t : XP.Narrow (f.years I)} {a : ℚ}
variable {u : Paid e F m c t a pose}
variable {M : Type} {G : Face}
variable {wm : Qty → Prop} {y : Bare e G m c wm}
variable {d : Deal y.hall x.hall M} {d' : Deal y.hall u.hall M}
variable {q : MvPolynomial (Option F) ℂ} {χ : x.hall.cat → ℂ}
variable {r : ℕ} {v : ℝ}
variable {o : Orb x.finder u.finder u.lens x.scope u.scope}

/-- Paid panel indices used in the overlap. -/
abbrev footprint (x : Bare e F m c wide) (u : Paid e F m c t a pose)
    (g : Glint x.finder u.finder u.lens x.scope u.scope)
    (k : g.plate.format.Label) : u.hall.batch.ix :=
  Pair.Batch.sum (g.tile' ∘ g.plate.panel.entry g.plate.budget k)

/-- Make a joint bridge with prescribed footprints, with the resulting
charge readings at both ends as for `Bridge.ledge`. -/
theorem silver (transit : Change x u y d d')
    (earn : Earns t U F a m c r v χ q) (ho : o.Good) :
    ∃ (h : Landing (f.A U)) (p : Port u.hall.batch h) (r : Port x.hall.batch h)
        (w : h.cat → ℝ),
      Overlap d'.swap.batch d.swap.batch (x.setup.booth o.band o.plate.budget o.price) p r ∧
      (∀ {A B} (ϕ : Mor (Pocket.passive e.d (f.zone U) A) (Pocket.passive e.d (f.zone U) B)),
        (p.seed.app A).inv ≫ₐ p.send.map (u.setup.stage.cast.map ϕ) ≫ₐ (p.seed.app B).hom =
        (r.seed.app A).inv ≫ₐ r.send.map (x.setup.stage.cast.map ϕ) ≫ₐ (r.seed.app B).hom) ∧
      (∀ i, ∃ k, p.idx i = footprint x u o.toGlint k) ∧
      h.Bounded w ∧ cr χ = w ∘ r.obj ∧
      ∀ Z, eval 0 (diff q (u.O.venue.P.χ Z)) = (w (p.obj Z) : ℂ) := by
  obtain ⟨k, cash⟩ := earn.credit
  obtain ⟨μ, bal, old, new⟩ := ho.balance cash
  obtain ⟨E, hE, mE, ext, scale, lights⟩ := ho.lights
  obtain ⟨h, r, p, w, ov, bdd, dry, wet, sway, pick⟩ :=
    Janus.twinBridge x.setup u.setup o.band o.price (δ := o.δ)
      ho.old_shift ho.new_shift scale lights (D := d.swap) (D' := d'.swap)
      transit.orbRule bal
  refine ⟨h, p, r, w, ov, sway, pick, bdd, funext fun Z => ((dry Z).trans (old Z)).symm,
    fun Z => ?_⟩
  rw [(wet Z).trans (new Z)]
  exact Complex.ext rfl (earn.reading Z)

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier
