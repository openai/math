module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.White
public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Silt
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Depths
import OAI.NumberTheory.Langlands.Witt.Frame.FrameFil
import OAI.NumberTheory.Langlands.Witt.BracketTheory
import Mathlib.RingTheory.Henselian

/-!
# A white marking is an infinitesimal anchoring
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.OAI.NumberTheory.Langlands.Witt Filter _root_.Topology

variable {G : Ground} {R : Roster} {S : Shape R}

namespace FieldOver

variable (F : FieldOver G)

lemma sand_local {s} (hs : 0 < s) : IsLocalHom (Coset.sand F.W (F.depth s)) := by
  apply isLocalHom_of_le_jacobson_bot
  rw [Tags.comap_depth]
  exact bracket_le_jacobson (div_pos hs (Real.log_pos (by exact_mod_cast
    (Fact.out : G.p.Prime).one_lt)))

private lemma pass (x : F.Frame) :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ a : F.W, x - algebraMap F.W F.Frame a ∈ F.depth s) ↔
    (F.residueFrame x).Fil 0 := by
  have pos := Real.log_pos (show (1:ℝ) < G.p by exact_mod_cast (Fact.out : G.p.Prime).one_lt)
  rw [residueFrame,RingHom.comp_apply, Laurent.fil_map_iff F.resEquiv.symm.injective]
  simp only [Witt.Frame.algebraMap_eq]
  constructor
  · intro h
    obtain ⟨s,hs,a,ha⟩ := (eventually_mem_nhdsWithin.and h).exists
    exact Witt.Frame.red_fil (div_pos hs pos)
      (Witt.Frame.mem_fil.mpr ⟨_, Laurent.fil_of a, ha⟩)

  · intro h
    obtain ⟨s,hs,hx⟩ := Witt.Frame.fil_small_of_red h
    obtain ⟨a,ha,h⟩ := Witt.Frame.mem_fil.mp hx
    obtain ⟨a,rfl⟩ := Laurent.fil_zero_iff.mp ha
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (mul_pos hs pos))]
      with t ht
    exact ⟨a,Witt.Frame.ideal_anti ((div_le_iff₀ pos).mpr ht) h⟩

lemma beached (x : Gauge G.n G.E F.Frame) :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), Coset.Close (F.depth s) (Coset.mk F.W x) (Coset.mk F.W 1)) ↔
      Gauge.map F.residueFrame x ∈ Gauge.laurent.range := by
  refine Iff.trans ?_ Gauge.bounded_zero_iff
  have pos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := eventually_mem_nhdsWithin
  rw [eventually_congr
    (pos.mono (fun _ h => Coset.silt_close_one _ (F.sand_local h) x))]
  simp only [eventually_and,eventually_all,pass]
  rw [Gauge.Bounded, ← map_inv]
  simp only [neg_zero]
  rfl

end FieldOver


lemma Scene.Framed.white_iff {F : FieldOver R.toGround} {C : Scene S F}
    (x : C.Framed) :
    x.pilot.badge.White ↔ ∀ i, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Coset.Close (F.depth s) ((x.strings i).lat (Fin.last _)) (Coset.mk F.W 1) :=
  forall_congr' fun i => by
    rw [Scene.Framed.pilot_g,← F.beached,(x i).mk_close]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

