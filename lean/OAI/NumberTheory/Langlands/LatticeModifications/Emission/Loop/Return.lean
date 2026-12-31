module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walker
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop.LoopTrack
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# XP trip over a loop

The loop consists of

* a slow replay (qualified by triviality of a horizontal shift),
* a walk from the slow to the fast copy (qualified by an Oath), and
* a scan at that fast tempo (sampling identical offices).

When XP-backed all along, this is a trip from the station to a family
of copies of itself.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop

open XP Supply _root_.CategoryTheory Filter

variable {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Script}
  {y : Year K S} {p : y.Buttons} {s : ℕ → ℕ}
  {A : S.Request} {g F : Face} {a : ℚ} {t : Torch y y.lamp}
  {i : (S.theme I).Pad U}

abbrev annual (t : Torch y y.lamp) (I : Type) : Narrow (years y I) := fun _ => t

abbrev slowBranch (U : UFrame I) : U.Branch (two U) :=
  .left U (fun _ => U)

abbrev pledge (U : UFrame I) (p : y.Buttons) (s : ℕ → ℕ) (A : S.Request)
    (g F : Face) (a : ℚ) (t : Torch y y.lamp) :=
  Oath (U := U) ⊤ (buttons p I) s (patch A I) g F a (annual t I)

omit [Serre.Available] in
lemma backed_of_pledge
    (o : pledge U p s A g F a t)
    (h : Ground U y p s A g F) (fit : Fits A g F i) :
    (annual t I).Backed U g a i.data (buttons p I) s :=
  o.backed (Oath.stand h fit)

/-- Some reusable seed money for a slow replay. -/
def EchoFlame (U : UFrame I) (p : y.Buttons) (g : Face) (t : Torch y y.lamp) : Prop :=
  ∃ k : Shift (years y I) (slowBranch U) (years y _),
    k.Trivial ∧ k.Ignited (buttons p I) (buttons p _) ∧
      ∀ m n, Twinkles k.calendar g (annual t I) (annual t _) m n

set_option backward.isDefEq.lazyProjDelta false

lemma echo_fly [BareLaw] [ShineLaw] (c z : Seal.Mode)
    (h : Ringing U y p s A g F) (fit : Fits A g F i)
    (o : pledge U p s A g F a t) (d : pledge (two U) p s A g F a t)
    (flame : EchoFlame U p g t) :
    BP.Fly c (railPath g) ((annual t I).gadget U g a i.data z)
      ((annual t _).gadget (two U) g a (left i).data z)
      ((bareDepot K c).echo (years y I) (slow U) g i.data) 1 := by
  obtain ⟨k, t₀, spark, twinkles⟩ := flame
  have f₂ := h.slow_fits fit
  have air : k.Air (buttons p I) (buttons p _) s g i.data (left i).data 1 := by
    refine ⟨spark, h.once.grown fit, h.twice.grown f₂, t₀.links _, one_pos, ?_⟩
    refine tendsto_const_nhds.congr (fun j => ?_)
    exact (div_self ((i.data.scale ((slow U) j)).unit_pos _).ne').symm
  have e : (bareDepot K c).emit k g i.data (left i).data =
      (bareDepot K c).echo (years y I) (slow U) g i.data :=
    (bareLaw K c).replay.trivial t₀ air
  rw [← e]
  exact ShineLaw.forth c z ⟨air, backed_of_pledge o h.once fit,
    backed_of_pledge d h.twice f₂, twinkles ..⟩

lemma trip [BareLaw] [ShineLaw] [BoostLaw] [Service] [Theme.GrowLaw] [SpreadLaw]
    (c z : Seal.Mode)
    (h : Ringing U y p s A g F) (fit : Fits A g F i)
    (o : pledge U p s A g F a t) (d : pledge (two U) p s A g F a t)
    (flame : EchoFlame U p g t) :
    BP.Trip c (railPath g) ((annual t I).gadget U g a i.data z) U
      (fun _ => (annual t I).gadget U g a i.data z)
      ((bareDepot K c).accel y A g F i) 1 := by
  have f₂ := h.fast_fits fit
  have fly := (echo_fly c z h fit o d flame).trans
    (Oath.walk d h.twice c z (h.slow_fits fit) f₂ (cross fit fit))
  have spread : Spread (.id (two U)) (buttons p _) s g a (annual t _) (right i).data :=
    ⟨h.festival.choir f₂ (waves fit), backed_of_pledge d h.twice f₂,
      .of_forall fun _ => backed_of_pledge o h.once fit⟩
  obtain ⟨_, scan⟩ := SpreadLaw.takes c z spread
  exact ⟨_, _, _, _, _, _, _, fly, scan, Category.assoc .., by rw [mul_one, mul_one]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop
