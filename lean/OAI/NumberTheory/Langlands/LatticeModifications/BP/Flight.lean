module

public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Score
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Checkout
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Writer
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Pulling credits along itineraries
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BP

open CategoryTheory DG Lab
open Venue (Writer)
variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
  {A B : Scene L} {X : Gadget A M} {Y : Gadget B M}
  {m : Seal.Mode} {p : Route ι κ}
  {w : Spec κ} {k r s : ℝ}

section Collect

variable {V W : Venue M}
  {t : V.C.Obj → V.C.Obj → Prop} {u : W.C.Obj → W.C.Obj → Prop}
  {G : V.C ⟶ W.C} {q : W.C.Obj → ℂ}

/-- Same Euler reading, or same twin estimate. -/
theorem Accurate.collect (v : V.Staffed) (h : W.Staffed)
    (g : Shows G s) (a : Accurate W u q w)
    (twin : ∀ x y, t x y → u (G.obj x) (G.obj y)) :
    Accurate V t (G.collect s q) w := by
  have := v.finite
  have l := Venue.Leg.of_shows v h g
  have income (x) : s⁻¹ • w.writer (W.P.χ (G.obj x)) = w.writer (V.P.χ x) := by
    apply (inv_smul_eq_iff₀ l.pos.ne').mpr
    simpa only [Venue.promote_id] using l.writer v h.here w.writer x
  constructor
  · intro e x
    rw [DMap.collect_apply, a.prescribed e, income]
  · intro x y e
    rw [DMap.collect_apply, DMap.collect_apply, ← income, ← income y, ← smul_sub, ← smul_sub,
      a.change _ _ (twin x y e)]

theorem Accurate.related {y : Y.V.C.Obj → ℂ} (a : Accurate Y.V Y.twins y w)
    (v : Y.V.Staffed) (c : IsCharge (C := Y.V.C.triCat) y) :
    Accurate Y.V (Related Y) y w := by
  refine ⟨a.prescribed, ?_⟩
  rintro _ _ ⟨_,_,t,⟨i⟩,⟨j⟩⟩
  rw [IsCharge.iso c i, IsCharge.iso c j, v.bench.χ_iso i, v.bench.χ_iso j]
  exact a.change _ _ t

theorem Shows.leg (v : V.License L p) (h : W.Staffed) (g : Shows G s) :
    V.Leg W L p p G s :=
  fun _ hz => Venue.Leg.of_shows v.toStaffed h g (v.safe.maps_closed hz)

end Collect

variable [BookLaw] {f : (A.sec m).C ⟶ (B.sec m).C} {F : X.V.C ⟶ Y.V.C}
    {x : (A.sec m).C.Obj → ℂ} {y : (B.sec m).C.Obj → ℂ}

theorem Score.isCharge (h : Score m p X w k x) (v : Valid m p X) :
    IsCharge (C := (A.sec m).C.triCat) x :=
  let ⟨_, c, b, t, _⟩ := h
  t.isCharge v.license (b.through c)

variable [Price.InitialAPI] [SealLaw]

theorem Escort.pull (d : Escort m p X Y f F r) (twin : Carries X Y F)
    (h : Score m p Y w k y) : Score m p X w k (f.collect r y) := by
  have l := d.left.license
  have r₁ := d.right.license
  obtain ⟨q, c, b, t, a⟩ := h
  obtain ⟨s, g⟩ := d.showF
  have leg := g.leg l r₁.toStaffed
  have sale := d.left.sold.sold.tender (F.collect s q)
  rw [Scene.CheckAcross.collect d.check d.left.ready l r₁ d.run leg (b.through c) sale t]
  exact ⟨_, c.collect .., b.collect_quotes leg.base, sale,
    (a.related r₁.toStaffed c).collect l.toStaffed r₁.toStaffed g twin⟩

theorem Escort.push [IsIso f] [IsIso F]
    (d : Escort m p X Y f F r) (twin : Carries Y X (inv F))
    (h : Score m p X w k x) : Score m p Y w k ((inv f).collect r⁻¹ x) := by
  have l := d.left.license
  have r₁ := d.right.license
  obtain ⟨q, c, b, t, a⟩ := h
  obtain ⟨s, g⟩ := d.showF
  have leg := g.leg l r₁.toStaffed
  have i : Shows (inv F) s⁻¹ := fun _ hz => (g hz).inv
  have ji := i.leg r₁ l.toStaffed
  have sale := d.right.sold.sold.tender ((inv F).collect s⁻¹ q)
  have through := ji.through (b.through c)
  have e := Scene.CheckAcross.collect d.check (x := x) d.left.ready l r₁ d.run leg through
    (by rw [c.collect_inv F leg.pos.ne']; exact t) sale
  rw [← e, (sale.isCharge r₁ through).inv_collect f (d.run L.base_mem).pos.ne']
  exact ⟨_, c.collect .., b.collect_quotes ji.base, sale,
    (a.related l.toStaffed c).collect r₁.toStaffed l.toStaffed i twin⟩

omit [BookLaw] [Price.InitialAPI] [SealLaw] in
theorem Fly.valid (e : Fly m p X Y f r) :
    Valid m p X ∧ Valid m p Y := by
  induction e with
  | nil v => exact ⟨v,v⟩
  | forth d => exact ⟨d.left,d.right⟩
  | back d => exact ⟨d.right,d.left⟩
  | trans _ _ u v => exact ⟨u.1,v.2⟩

theorem Fly.pull (e : Fly m p X Y f r)
    (h : Score m p Y w k y) : Score m p X w k (f.collect r y) := by
  induction e with
  | nil v =>
    rwa [(h.isCharge v).collect_id]
  | forth d t => exact d.pull t h
  | back d t => exact d.push t h
  | trans _ e u v =>
    rw [(h.isCharge e.valid.2).collect_comp]
    exact u (v h)

end OAI.NumberTheory.Langlands.LatticeModifications.BP
