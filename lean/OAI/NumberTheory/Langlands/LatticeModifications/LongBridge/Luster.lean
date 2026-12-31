module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Knit.Shine
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Merge
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Light

/-! Knitted light: compatibility between ranked flattening and Air. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT
namespace Luster

variable [Serre.Available.{0}] {I K : Type} {J : I → Type}
    {U : UFrame I} {V : ∀ i, UFrame (J i)} {W : UFrame K}
    (r : W.Reindex (U.bind V))
    (H : ∀ i, J i → Heart)
    (p : ∀ i, J i → PIT.Film)

abbrev upper := Knit.plain U (fun i => haze (V i) (p i)) W r
abbrev fibers i j := (H i j).C

variable {H p}
variable (L : ∀ i, LightPath (p i) (H i))

abbrev path :
    LightPath (fun k => p (r k).1 (r k).2) (fun k => H (r k).1 (r k).2) where
  inc k := (L (r k).1).inc (r k).2
  sat k := (L (r k).1).sat (r k).2
  cost k := (L (r k).1).cost (r k).2
  clear k := (L (r k).1).clear (r k).2
  lift k := (L (r k).1).lift (r k).2

lemma emits : (upper r p).Emits (C := fun i => (tray (V i) (H i)).cat)
    (fun i => (L i).beam (V i)) where
  exact i := (L i).beam_exact _
  price i X := by
    unfold Knit.price
    rw [show (upper r p).a i = 1 from rfl, ENNReal.ofReal_one, div_one]
    exact (L i).ν_beam (V i) X

/-- Ambient light after merging agrees strictly with knitting row light. -/
theorem merge_beam :
    (Merge.merge r (fibers H)).seq ((path r L).beam W) =
      (emits r L).shine := by
  refine ULPlan.double_fun_ext (Merge.row V (fibers H)) _ (fun _ => rfl) ?_
  intro X Y f
  erw [AF.seq_map, Merge.map, LightPath.beam_map]
  rw [ULPlan.double, (emits r L).shine_map]
  simp_rw [LightPath.beam_map]
  let imgs (Z : (Merge.step U V (fibers H)).cat) i j :=
    (L i).inc j ((Z.rep i).rep j)
  exact heq_of_eq ((upper r p).map (imgs X) (imgs Y)
    (fun i j => ((L i).inc j).map (f i j))).symm

variable (p)

abbrev shorts (i) (j) := (p i j).Short

/-- Merging iterated amber. -/
abbrev resinMerge : AF (glass U (fun i => amber (V i) (p i))).C
    (amber W (fun k => p (r k).1 (r k).2)).C :=
  Merge.merge r (fibers (shorts p))

abbrev lightFlat := light W (fun k => p (r k).1 (r k).2)

variable (X Y : (U.ranked (fun i => (amber (V i) (p i)).C)).cat)

lemma light_obj :
    lightFlat r p (resinMerge r p X) =
      (upper r p).air.obj (fun i => light (V i) (p i) (X.rep i)) := rfl

lemma light_map (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (lightFlat r p).map ((resinMerge r p).map ((U.ranked _).map X Y f)) =
      (upper r p).air.map (fun i => (light (V i) (p i)).map (f i)) := by
  let F := (resinMerge r p).seq (lightFlat r p)
  apply eq_of_heq
  change F.map ((U.ranked _).map X Y f) ≍
    (upper r p).air.map (fun i => (light (V i) (p i)).map (f i))
  rw [show F = _ from merge_beam r (fun i => amberPath (p i))]
  exact heq_of_eq ((emits r (fun i => amberPath (p i))).shine_map X Y f)

lemma light_sub (s : ∀ i, Sb (X.rep i)) :
    (lightFlat r p).sub ((resinMerge r p).sub ((U.ranked _).sub X s)) =
      (upper r p).air.cut (fun i => (light (V i) (p i)).sub (s i)) := by
  let F := (resinMerge r p).seq (lightFlat r p)
  have e : (resinMerge r p).Exact := (Merge.scales r (fibers (shorts p))).exact
  refine (e.seq_sub _ _).symm.trans ?_
  apply eq_of_heq
  change F.sub ((U.ranked _).sub X s) ≍
    (upper r p).air.cut (fun i => (light (V i) (p i)).sub (s i))
  rw [show F = _ from merge_beam r (fun i => amberPath (p i))]
  exact heq_of_eq ((emits r (fun i => amberPath (p i))).shine_sub X s)

end Luster
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
