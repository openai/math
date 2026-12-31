module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI
import OAI.NumberTheory.Langlands.ULPlan.TotalJump
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-! Meal functor on held packets. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Filter
open scoped Ac Topology

variable [Serre.Available.{0}] {I : Type} {M : Machine I} {a b c : Batch M.N}
variable {U : UFrame I} {p : Lamps M}

lemma len_meal (h : (plank U p).ok (glow p a)) :
    Tendsto (fun i => len _ (glow p a i)) U.f (𝓝 (len _ (meal U p a))) := by
  unfold meal
  rw [(plank U p).totalObj_eq _ h]
  exact U.ranked_transfers _ ((plank U p).obj _ h)

lemma mealMap_id (U : UFrame I) (p : Lamps M) (a : Batch M.N) :
    mealMap U p (.id M a) = aid _ := by
  refine Eq.trans ((plank U p).totalMap_congr ?_) ((plank U p).totalMap_aid _)
  refine .of_forall fun i => ?_
  change (p i).eye.map ((Tape.id M a).fire i) = _
  rw [Tape.fire_id, Bench.Eye.map_aid]

lemma mealMap_congr (p : Lamps M) {f g : Tape M a b} (e : f.Same U g) :
    mealMap U p f = mealMap U p g :=
  (plank U p).totalMap_congr (e.fire.mono fun i hi => congrArg (p i).eye.map hi)

lemma mealMap_seq (f : Tape M a b) (g : Tape M b c)
    (h : (plank U p).ok (glow p b)) :
    mealMap U p (f.seq g) = mealMap U p f ≫ₐ mealMap U p g := by
  unfold mealMap
  rw [(plank U p).totalMap_seq _ _ _ _ _ (fun _ _ => h)]
  refine (plank U p).totalMap_congr (.of_forall fun i => ?_)
  change (p i).eye.map ((f.seq g).fire i) = _
  rw [Tape.fire_seq, Bench.Eye.map_seq]
  rfl

lemma mealMap_isIso_of_annual {f : Tape M a b} (h : ∀ᶠ i in U.f, (f.map p i).IsIso) :
    (mealMap U p f).IsIso := by
  have e : (plank U p).ok (glow p a) ↔ (plank U p).ok (glow p b) :=
    ⟨fun ⟨c, hc⟩ => ⟨c, (h.and hc).mono fun _ z => ((len _).isIso z.1).symm.trans_le z.2⟩,
     fun ⟨c, hc⟩ => ⟨c, (h.and hc).mono fun _ z => ((len _).isIso z.1).trans_le z.2⟩⟩
  choose! g hg using fun i (hi : (f.map p i).IsIso) => hi
  unfold mealMap
  refine ⟨(plank U p).totalMap _ _ g, ?_, ?_⟩
  · rw [(plank U p).totalMap_seq _ _ _ _ _ (fun hx _ => e.mp hx)]
    exact ((plank U p).totalMap_congr (h.mono fun i hi => (hg i hi).1)).trans
      ((plank U p).totalMap_aid _)
  · rw [(plank U p).totalMap_seq _ _ _ _ _ (fun hx _ => e.mpr hx)]
    exact ((plank U p).totalMap_congr (h.mono fun i hi => (hg i hi).2)).trans
      ((plank U p).totalMap_aid _)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
