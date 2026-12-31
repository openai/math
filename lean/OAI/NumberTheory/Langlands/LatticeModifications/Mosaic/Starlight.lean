module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Weather
public import OAI.NumberTheory.Langlands.AG.Pennon.Push
public import OAI.NumberTheory.Langlands.QCProd
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Frill
public import OAI.NumberTheory.Langlands.AG.Pennon.Bridge
import OAI.NumberTheory.Langlands.AG.Glass.Lenses

/-!
# Exceptional stage classifier
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

namespace Mosaic
open QC Pennon
variable (p k) (a : Mosaic w)

abbrev sky := QC.prod (a.sextant p k) (unit _)

lemma sky_bundle : (a.sky p k).IsBundle :=
  fun _ x => (a.sextant_bundle p k x).prod ((unit_isLine _).isBundle x)

def clearSky : Weather p (Pennon (a.sky p k)) :=
  ⟨fun l => a.Hits l.1 ∧ ∀ t ∈ l.2.sub, a.Low l.1 t.1⟩

variable [Finite E] [Grass.API]

abbrev stars := QC.prod (a.frill p k) (unit _)

lemma stars_rank : (a.stars p k).HasRank (a.dim + 1) :=
  fun _ x => (a.frill_rank p k x).prod (unit_isLine _ x)

def shine : a.stars p k ⟶ (QC.pull (a.tileChain p k)).obj (a.sky p k) :=
  prodHom (a.plumb p k) (𝟙 _)

lemma shine_split : SplitIncl (a.shine p k) := by
  intro _ x
  obtain ⟨r,e⟩ := a.plumb_split x
  exact ⟨r.prodMap LinearMap.id,fun _ => Prod.ext (e _) rfl⟩

abbrev starlight := (Pennon (a.stars p k)).perfection p

abbrev lofty : a.starlight p k ⟶ a.tile p k :=
  perfection.proj p _ ≫ π _

abbrev starboard : a.starlight p k ⟶ Pennon (a.sky p k) :=
  perfection.proj p _ ≫ push (a.shine_split p k) ≫ Pennon.pull _ _

lemma starboard_π :
    a.starboard p k ≫ π _ = a.lofty p k ≫ a.tileChain p k := rfl

lemma starlight_local : PerfectLocal p (a.starlight p k) :=
  Pennon.perfectLocal p (a.stars_rank p k).isBundle

lemma starboard_glass : Glass (a.clearSky p k) (a.starboard p k) := by
  refine (((a.centered_glass p k).base (pull_pb (a.sky p k) _).flip).compound (H' := a.clearSky p k)
    (push_glass p (a.shine_split p k) ((a.sky_bundle p k).pull _)) ?_
    (fun _ h => h.1)).perfected
  intro K _ _ _ _ l
  constructor
  · intro h
    refine ⟨l.1.2,fun t ht => ?_⟩
    obtain ⟨u,e⟩ := h ⟨t,ht⟩
    exact (a.low_iff_plumb l.1 _).mpr ⟨u.1,congrArg Prod.fst e⟩
  · intro h v
    obtain ⟨u,e⟩ := (a.low_iff_plumb l.1 _).mp (h.2 _ v.2)
    exact ⟨(u,v.val.2),Prod.ext e rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
