module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wind

/-! # Basic stage choices for years -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open DG PIT Supply
open _root_.CategoryTheory Filter

noncomputable section

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I}
  {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}

/-- Setting the scene for any grown year window. -/
def Sweet (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) :=
  ∃ p s d, x.Age U p s d F m

lemma Age.sweet {p s d} (h : x.Age U p s d F m) : x.Sweet U F m :=
  ⟨p, s, d, h⟩

abbrev choir (x : Years K S) (U : UFrame I) :=
  Bench.thread U (fun i => (x i).bench)

namespace Sweet

variable (h : x.Sweet U F m)

include h

lemma balance (i) : (x i).lamp.Balanced := by
  obtain ⟨_, _, _, ha⟩ := h
  exact ha.lamp i

abbrev setting : Bench.Setting U (fun i => (x i).bench) where
  H i := (x i).lamp.H
  eye i := (x i).lamp.eye
  one := tendsto_const_nhds.congr fun i => (h.balance i).scale.symm

abbrev watts : h.setting.Watts := fun i =>
  Classical.choice (h.balance i).runs

end Sweet

variable [Serre.Available.{0}]

abbrev tome (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) :
    Folio (x.machine m) Idle F :=
  let b := (x.stage U).bill F m
  ⟨b.edict, b.reader, (x.stage U).hedge m F, b.stamp⟩

namespace Sweet

open scoped Ac

def total (h : x.Sweet U F m) (b : (x.tome U F m).Bound) (v p hv) :
    IsoA ((x.tome U F m).roll.obj v p) (h.setting.see (Folio.wire b v p hv)) :=
  h.setting.plan.totalIso _ (h.setting.ok (Folio.wire b v p hv))

def leaf (h : x.Sweet U F m) (b : (x.tome U F m).Bound) :
    (x.tome U F m).Liner h.setting where
  bound := b
  view := AF.id _
  mask _ := ()
  row v p hv := (total h b v p hv).hom

variable (h : x.Sweet U F m) (b : (x.tome U F m).Bound)
local notation "B" => x.tome U F m

lemma turn {v w p q} (hv hw)
    (u : MX _ ((B).box v p) ((B).box w q)) :
    (B).reader.map _ _ u ≫ₐ (total h b w q hw).hom =
    (total h b v p hv).hom ≫ₐ (leaf h b).read hv hw u :=
  h.setting.plan.totalMap_hom _ _
    (h.setting.ok (Folio.wire b v p hv))
    (h.setting.ok (Folio.wire b w q hw))
    ((x.viewer m).map u)

theorem bare : (leaf h b).Bare where
  scale := AF.scales_id _
  split v p hv := by
    obtain ⟨g,t,_⟩ := (total h b v p hv).hom_isIso
    exact ⟨g,t⟩
  ray v _ _ u hv hw := turn h b hv hw ((B).ray v u)
  stroke e p hv hw := turn h b hv hw ((B).stroke e p)
  iso v p hv := (total h b v p hv).hom_isIso

lemma isOpen (h : x.Sweet U F m) : (B).Open := by
  obtain ⟨_, _, _, ha⟩ := h
  exact ⟨rfl, ha.scenery.regionSeed⟩

end Sweet

end

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
