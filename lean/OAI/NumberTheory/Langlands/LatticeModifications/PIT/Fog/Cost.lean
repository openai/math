module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.Serre.Desc

/-!
# Cost in the through-fog category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog

open Filter
open scoped Ac Topology ENNReal

variable [Serre.Available.{0}]
variable {I : Type} (g : Fog I)

/-- Finite gauged cost. -/
def Finite (X : g.world) : Prop := g.ν X ≠ ⊤

/-- Strict representative. -/
abbrev repr : g.world → g.sky := g.quo.repr

theorem tendsto_cost (X : g.sky) :
    Tendsto (fun i => ENNReal.ofReal (g.cost X i)) g.U.f (𝓝 (g.ν (g.F X))) :=
  (g.U.ultra.map _).le_nhds_lim

theorem ofReal_eq_ν (X : g.sky) {c : ℝ} (h : Tendsto (g.cost X) g.U.f (𝓝 c)) :
    ENNReal.ofReal c = g.ν (g.F X) :=
  tendsto_nhds_unique (ENNReal.tendsto_ofReal h) (g.tendsto_cost X)

theorem tendsto_cost_real (X : g.sky) (h : g.Finite (g.F X)) :
    Tendsto (g.cost X) g.U.f (𝓝 (g.ν (g.F X)).toReal) :=
  ((ENNReal.tendsto_toReal h).comp (g.tendsto_cost X)).congr
    (fun i => ENNReal.toReal_ofReal (g.nonneg X i))

theorem ν_le (X : g.sky) {c : ℝ} (h : ∀ᶠ i in g.U.f, g.cost X i ≤ c) :
    g.ν (g.F X) ≤ ENNReal.ofReal c :=
  le_of_tendsto (g.tendsto_cost X) (h.mono fun _ => ENNReal.ofReal_le_ofReal)

theorem finite_iff (X : g.sky) :
    g.Finite (g.F X) ↔ ∃ c : ℝ, ∀ᶠ i in g.U.f, g.cost X i ≤ c := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := exists_gt (g.ν (g.F X)).toReal
    exact ⟨c, (g.tendsto_cost_real X h).eventually (ge_mem_nhds hc)⟩
  · rintro ⟨c,h⟩
    exact ((g.ν_le X h).trans_lt ENNReal.ofReal_lt_top).ne

theorem ν_eq_zero (X : g.world) : g.ν X = 0 ↔ IsZeroA X := by
  change g.ν X = 0 ↔ aid (g.F (g.repr X)) = 0
  rw [g.zero_iff]
  constructor
  · intro h
    have e : g.Finite (g.F (g.repr X)) := ne_of_eq_of_ne h ENNReal.zero_ne_top
    simpa only [show g.ν (g.F (g.repr X)) = 0 from h, ENNReal.toReal_zero] using
      g.tendsto_cost_real _ e
  · intro h
    exact (g.ofReal_eq_ν _ h).symm.trans ENNReal.ofReal_zero

theorem ν_zero : g.ν 0 = 0 := (g.ν_eq_zero _).mpr (Mor.aid_zero _)

private theorem exact_sky {X Y Z : g.sky} {f : Mor X Y} {k : Mor Y Z} (h : ExactA f k) :
    g.ν (g.F Y) ≤ g.ν (g.F X) + g.ν (g.F Z) :=
  le_of_tendsto_of_tendsto' (g.tendsto_cost Y) ((g.tendsto_cost X).add (g.tendsto_cost Z))
    (fun i => (ENNReal.ofReal_le_ofReal (g.cost_exact h i)).trans ENNReal.ofReal_add_le)

private theorem monic_sky {X Y : g.sky} {f : Mor X Y} (h : (g.quo.F.map f).Monic) :
    g.ν (g.F X) ≤ g.ν (g.F Y) := by
  have k : g.ν (g.F f.ker.obj) = 0 :=
    (g.ν_eq_zero _).mpr ((g.quo.null_iff _).mp ((g.quo.map_monic_iff _).mp h))
  simpa only [k, zero_add] using exact_sky g f.exact_ker

private theorem epic_sky {X Y : g.sky} {f : Mor X Y} (h : (g.quo.F.map f).Epic) :
    g.ν (g.F Y) ≤ g.ν (g.F X) := by
  have k : g.ν (g.F f.range.quot) = 0 :=
    (g.ν_eq_zero _).mpr ((g.quo.null_iff _).mp ((g.quo.map_epic_iff _).mp h))
  simpa only [k, add_zero] using exact_sky g f.exact_range

variable {X Y Z : g.world}

theorem ν_monic {f : Mor X Y} (h : f.Monic) : g.ν X ≤ g.ν Y := by
  obtain ⟨W, s, k, hs, e⟩ := g.quo.right_roof (X := g.repr X) (Y := g.repr Y) f
  have i := g.quo.map_isIso hs
  have m : (g.quo.F.map k).Monic := e ▸ i.monic.seq h
  exact (epic_sky g i.epic).trans (monic_sky g m)

theorem ν_epic {f : Mor X Y} (h : f.Epic) : g.ν Y ≤ g.ν X := by
  obtain ⟨W, s, k, hs, e⟩ := g.quo.right_roof (X := g.repr X) (Y := g.repr Y) f
  have i := g.quo.map_isIso hs
  have m : (g.quo.F.map k).Epic := e ▸ i.epic.seq h
  exact (epic_sky g m).trans (monic_sky g i.monic)

theorem ν_iso (a : IsoA X Y) : g.ν X = g.ν Y :=
  le_antisymm (g.ν_monic a.hom_monic) (g.ν_epic a.hom_epic)

theorem ν_shortExact {f : Mor X Y} {k : Mor Y Z} (h : ShortExactA f k) :
    g.ν Y ≤ g.ν X + g.ν Z := by
  obtain ⟨S,e,e',-⟩ := g.quo.lift_short (A := X) (B := Z) (X := g.repr Y) h
  rw [← g.ν_iso (Y := X) e, ← g.ν_iso (Y := Z) e']
  exact exact_sky g S.short.exact

theorem ν_exact {f : Mor X Y} {k : Mor Y Z} (h : ExactA f k) :
    g.ν Y ≤ g.ν X + g.ν Z := by
  refine (g.ν_shortExact f.range.short).trans
    (add_le_add (g.ν_epic f.factor_epic) ?_)
  rw [h.range, g.ν_iso k.quotKerIsoRange]
  exact g.ν_monic k.range.incl_monic

namespace Finite
variable {g}

theorem sub (h : g.Finite Y) {f : Mor X Y} (m : f.Monic) : g.Finite X :=
  ne_top_of_le_ne_top h (g.ν_monic m)

theorem quot (h : g.Finite X) {f : Mor X Y} (e : f.Epic) : g.Finite Y :=
  ne_top_of_le_ne_top h (g.ν_epic e)

theorem iso (h : g.Finite X) (e : IsoA X Y) : g.Finite Y := h.quot e.hom_epic

theorem exact (x : g.Finite X) (z : g.Finite Z)
    {f : Mor X Y} {k : Mor Y Z} (h : ExactA f k) : g.Finite Y :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨x,z⟩) (g.ν_exact h)

end Finite

/-- Descend a family of yearly central endomorphisms through fog. -/
@[instance_reducible]
def descAT (a : ∀ i, AT (AF.id (g.C i)) (AF.id _)) : AT (AF.id g.world) (AF.id _) where
  app X := g.fuse.map (X := g.repr X) (Y := g.repr X) fun i => (a i).app _
  natural {X Y} f := by
    refine g.quo.rightFrac.natural (AF.id g.world) (AF.id _)
      (fun Z => g.fuse.map (X := g.repr Z) (Y := g.repr Z) fun i => (a i).app _) ?_ f
    intro A B k
    change g.F.map k ≫ₐ g.F.map (Ac.piMor (X := B) (Y := B) fun i => (a i).app _) =
      g.F.map (Ac.piMor (X := A) (Y := A) fun i => (a i).app _) ≫ₐ g.F.map k
    rw [← AF.map_seq, ← AF.map_seq]
    exact congrArg _ (Mor.pi_ext fun i => (a i).natural (k.coord i))

@[instance_reducible]
def τ : AT (AF.id g.world) (AF.id _) :=
  g.descAT fun i => (g.p i).τ

abbrev depth (X : g.world) : Mor X X := g.τ.app X

theorem depth_obj (X : ∀ i, g.C i) :
    g.depth (g.fuse.obj X) = g.fuse.map (fun i => (g.p i).depth (X i)) := rfl

theorem natural (f : Mor X Y) : f ≫ₐ g.depth Y = g.depth X ≫ₐ f :=
  g.τ.natural f

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog
