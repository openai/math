module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Root
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.LatticeModifications.Red

/-!
# Residue of any string

`station` uses the same Hom as `Scene.residueMap`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver

open Tags Filter Topology _root_.OAI.NumberTheory.Langlands.Witt

variable {G : Ground} (F : FieldOver G)
  {P : Profile G.n G.E} {t u : P.Panel → Tag G.p F.K}

private abbrev peel (t : P.Panel → Tag G.p F.K) :=
  residualMap G.σ t

def station (x : (ofTag P G.σ t).String) : (rational G.p P G.σ G.k).String :=
  x.map ((rationalHom _ _ _ F.resEquiv.symm.toRingHom).comp (residualMap ..))

private lemma peel_station (x : (ofTag P G.σ t).String) :
    (F.station x).map (rationalHom _ _ _ F.resEquiv.toRingHom) =
      x.map (F.peel t) := by
  rw [station, Tags.String.map_comp, ← Tags.String.map_comp (rationalHom _ _ _ _),
    ← rationalHom_comp,
    show F.resEquiv.toRingHom.comp F.resEquiv.symm.toRingHom = RingHom.id _
      from RingHom.ext F.resEquiv.apply_symm_apply, rationalHom_id, Tags.String.map_id]

variable {F} {x : (ofTag P G.σ t).String} {y : (ofTag P G.σ u).String}

/-- Station equality forces box agreement for sufficiently shallow boxes. -/
lemma eventually_synch (h : F.station x = F.station y) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, Tags.String.Synch s x y := by
  have e : x.map (F.peel t) = y.map (F.peel u) := by
    rw [← peel_station, ← peel_station, h]

  filter_upwards [eventually_all.2 fun j =>
      Coset.eventually_close_of_red (x := x.lat j) (y := y.lat j)
        (congrArg (·.lat j) e),
    eventually_all.2 fun j =>
      Coset.eventually_close_of_red (x := x.aux j) (y := y.aux j)
        (congrArg (·.aux j) e)] with s a b
  exact ⟨a,b⟩

lemma station_eq :
    F.station x = F.station y ↔ ∃ s > (0 : ℝ), Tags.String.Synch s x y := by
  refine ⟨fun h => (eventually_mem_nhdsWithin.and (eventually_synch h)).exists, ?_⟩
  rintro ⟨s,hs,e⟩
  have eq : x.map (F.peel t) = y.map (F.peel u) := Tags.String.ext
    (funext fun j => (e.lat j).red hs)
    (funext fun i => (e.aux i).red hs)
  rw [station,station,Tags.String.map_comp,Tags.String.map_comp]
  exact congrArg _ eq

variable (F)

private lemma peel_radio (z : (rational G.p P G.σ G.k).String) :
    (F.radio z).map (F.peel _) =
      z.map (rationalHom _ _ _ F.resEquiv.toRingHom) := by
  rw [radio, ← Tags.String.map_comp]
  congr 1
  refine Hom.ext rfl (RingHom.ext fun v => ?_)
  change Witt.Frame.red G.p F.K (Witt.Frame.of (Laurent.map (algebraMap G.k _) v)) = _
  rw [Witt.Frame.red_of, ← RingHom.comp_apply, ← Laurent.map_comp]
  rfl


lemma station_radio (z : (rational G.p P G.σ G.k).String) :
    F.station (F.radio z) = z := by
  rw [station,Tags.String.map_comp]
  change ((F.radio z).map (F.peel _)).map _ = _
  rw [peel_radio, ← Tags.String.map_comp, ← rationalHom_comp,
    show F.resEquiv.symm.toRingHom.comp F.resEquiv.toRingHom = RingHom.id _
      from RingHom.ext F.resEquiv.symm_apply_apply, rationalHom_id, Tags.String.map_id]

lemma radio_wave (x : (ofTag P G.σ t).String) :
    ∃ s > (0 : ℝ), Tags.String.Synch s x (F.radio (F.station x)) :=
  station_eq.mp (F.station_radio _).symm


lemma shift_link (j : G.J) {d} (h : Tags.String.LinkBox d x y) :
    Tags.String.LinkBox d (F.shift t j x) (F.shift u j y) :=
  ⟨fun i => (h.lat i).smul (.refl ..), h.aux⟩

lemma station_shift (j : G.J) (x : (ofTag P G.σ t).String) :
    F.station (F.shift t j x) = G.traj j (F.station x) := by
  rw [← F.station_radio (G.traj _ _), station_eq, radio_traj]
  obtain ⟨_,p,h⟩ := F.radio_wave x
  exact ⟨_,p,F.shift_link j h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver

