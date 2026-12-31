module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Theatre.Lane
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Pin

/-!
# The comparison behind the curtains
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

namespace Canvas

open CategoryTheory Sites Forms Global Shape Filter Topology

variable {k : Type} [Field k] [Points k]
  {C : Canvas k} {U : C.Scorebook} {i j : Shape}

theorem backstage_ext {x y : Γₘ (backstage U i).O}
    (h : x.app (C.stage _).origin = y.app (C.stage _).origin) : x = y := by
  refine Γₘ.ext fun X => ?_
  let f : X ⟶ (C.stage _).origin := Record.Chart.toChart X
  rw [← x.natural f, ← y.natural f,h]

private theorem omap_congr_base {R S : CommAlgCat k} {d : Deco R} {e : Deco S} {f g : R ⟶ S}
    (a : d.Hom e f) (b : d.Hom e g) (q : f = g) x : a.omap x = b.omap x := by
  subst g; rfl

namespace Theatre
variable {T : Theatre U} {b : C.Baton}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : T.hall.Music H}

abbrev ramp (C : Canvas k) (i : Shape) := (C.stage i).origin
abbrev walk (r : C.Rows i) : ramp C i ⟶ ramp C i :=
  (C.system.chart (index C.K i)).step r

theorem app_walk (a : T.hall.Active) (r : C.Rows i) x :
    (backstage U i).O.map (walk r).op x = (T.hall.row r).good.omap x := by
  refine omap_congr_base ((backstage U i).hom (walk r)) _ ?_ _
  erw [walk, Record.Chart.base_step]
  rw [← a.now r, a.base]
  exact congrArg Quiver.Hom.unop (C.system.run_identityPlan (i := index C.K i) r).symm
theorem app_jump (a : T.hall.Active) (f : C.Arrow i j) (p : C.Plan f)
    (x : Γₘ (backstage U j).O) :
    ((Songbook.mapping (backcloth U) f).gpull x).app (ramp C i) =
      (T.hall.jump f p).good.omap (x.app (ramp C j)) := by
  let u := C.system.door (Record.transport ..) f p
  let g : (C.sheet.map f).obj (ramp C i) ⟶ ramp C j := u.val
  have bg : (baseMap g).unop = C.base f p :=
    congrArg Quiver.Hom.unop (Record.System.base_door C.system _ f p)
  erw [Deco.Family.Mapping.gpull_app, ← x.natural g]
  change Deco.Hom.omap _ (((backstage U j).hom g).omap _) = _
  rw [← Deco.Hom.omap_comp]
  refine omap_congr_base _ _ ?_ _
  rw [Category.comp_id,a.base,bg]

variable [Recovery] (s : M.Performance b) (hi : Bare i)
theorem inHouse (x) :
    ∃ y : Γₘ (backstage U i).O, y.app (ramp C i) = hum s hi x :=
  take_sheet _ _ _ fun r =>
    (app_walk s.active r _).trans (s.note_row (note s hi x) r)
def actor (s : M.Performance b) (hi : Bare i) :
    H →ₗ[ℂ] Γₘ (backstage U i).O where
  toFun x := (inHouse s hi x).choose
  map_add' x y := backstage_ext (by
    erw [Γₘ.add_app]
    exact ((inHouse s hi _).choose_spec.trans (map_add ..)).trans
      (congrArg₂ (· + ·) (inHouse s hi _).choose_spec (inHouse s hi _).choose_spec).symm)
  map_smul' c x := backstage_ext (by
    erw [Γₘ.smul_app]
    exact ((inHouse s hi _).choose_spec.trans (map_smul ..)).trans
      (congrArg (c • ·) (inHouse s hi _).choose_spec).symm)

theorem act_note (x) :
    M.Note hi x ((actor s hi x).app (ramp C i)) :=
  (inHouse s hi x).choose_spec.symm ▸ note s hi x

theorem act_bijective : Function.Bijective (actor s hi) := by
  constructor
  · intro x y h
    apply s.note_injective (act_note s hi x)
    rw [h]; exact act_note ..
  · intro z
    obtain ⟨x,h⟩ := (s.note_lift hi (fun r =>
      (app_walk s.active r _).symm.trans (z.natural (walk r)))).exists
    exact ⟨x,backstage_ext ((act_note s hi x).unique h)⟩
theorem act_converges (x) (y) :
    (backstage U i).Converges (fun n => actor s hi (x n)) (actor s hi y) ↔
      Tendsto x atTop (𝓝 y) := by
  erw [Deco.Family.Converges, Deco.Family.globalSmall_iff (X := ramp C i)
    (fun X => ⟨Record.Chart.toChart X⟩)]
  simp only [← map_sub]
  exact (s.note_small (fun n => act_note s hi (x n - y))).symm.trans
    (tendsto_sub_nhds_zero_iff ..)

omit [Recovery] in
theorem bare {i} (h : ok i left) : Bare i := by cases i <;> exact h

variable [HaveOmega k]

def reveal (s : M.Performance b) : (concert s).Unmasked where
  solo hi := LinearEquiv.ofBijective _ (act_bijective s (bare hi))
  converges hi := act_converges s (bare hi)
  movement hi hj f x := backstage_ext <| by
    erw [app_jump s.active f (C.trans f).plan]
    exact (s.note_jump (bare hi) f _ (act_note s (bare hj) x)).unique (act_note ..)
  pull hi _ _ _ ρ x j := extendSolo b.phases.tags hi ρ x j _
    ((concert_note s (bare hi) ρ x j).unique (act_note ..))

end Theatre

end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
