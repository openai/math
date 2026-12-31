module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Bridge.Board
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Switch
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Duty

/-!
# Bridge services for high formation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

section
variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}
variable {q : Qty} {w : I → Qty} {d : I → Marker} {c : ℝ}
variable {a : Batch x.M.N} {b : Batch y.M.N}
variable {a' : Batch x.M.N} {b' : Batch y.M.N}
variable {B : Bight x y} (G : Bridge B) (X : Geo x) (Y : Geo y)

variable {r : Chest x Z} {r' : Chest y Z}
variable {W W' : Qty → Prop}


open Stereo
variable {G}

include X Y

theorem Bridge.Board.heat {t : Twin} (p : G.Board W r r')
    (R : Async y.hedge.st t r' W) :
    Async x.hedge.st t r W := by
  let N := Tandem x.hedge.st x.v.lamp {t.x} {t.y}
  have sn : ∀ q a, N q a → Sound x a :=
    fun _ _ n => Geo.sound_shoal n.toShoal n.holds
  intro q a b _ _ _ _ _ _ _ h u v w
  refine p.switch X Y R sn ?_ h u v w
  intro _ _ _ _ n g
  obtain ⟨v,e⟩ := G.over (sn _ _ n) g
  exact G.follow.tandem e n v

theorem Bridge.Board.uheat (p : G.Board W r r') (R : UAsync y.hedge.st r' W) :
    UAsync x.hedge.st r W := by
  have sn : ∀ q a, Swarm x.hedge.st q a → Sound x a :=
    fun _ _ n => Geo.sound_shoal n.toShoal (X.cal.hasRoom n)
  intro q a b _ _ _ _ _ _ _ h u v w
  refine p.switch X Y R sn ?_ h u v w
  intro _ _ _ _ n g
  obtain ⟨v,e⟩ := G.over (sn _ _ n) g
  exact G.follow.swarm e Y.cal n v

variable (G)

variable [GeneralizedBooleanAlgebra Z]

include G in
/-- Fee ratio wherever a common charge instance is paid.
-/
theorem Bridge.ratio (p : B.Pass W r r') {f f' v v'}
    (L : Recipe.Good x.hedge.st r W f)
    (R : Recipe.Good y.hedge.st r' W' f')
    (hx : Worthy x.hedge.st x.v.lamp v)
    (hy : Worthy y.hedge.st y.v.lamp v')
    (wh : White x q) (wx : W q) (wy : W' q) (z : Z) :
    f q z / v q = f' q z / v' q := by
  obtain ⟨_,w⟩ := X.stores
  obtain ⟨t,rfl,_,_,u⟩ := w q wh _ zero_lt_one
  obtain ⟨i,sp⟩ := G.base _ (X.sound u)
  have t' := G.float X Y u
  rw [one_mul] at t'
  have len := G.lengths i
  rw [hx.price u, one_mul, hy.price t'] at len
  have fee := congrFun (revenue_rate (L.earns wx u)
    ((revenue_paints G.left G.right (p wx u sp)).mpr (R.earns wy t'))) z
  rw [one_mul] at fee
  rw [len,fee,mul_div_mul_left _ _ (G.rate_pos X Y wh).ne']
  rfl

end

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}

variable {W : Qty → Prop}

section
variable (X : Geo x) (Y : Geo y)
variable {b : x.U.Branch y.U} {P : Projector x y b} {h : P.Plugged}
variable (G : Bridge (Bight.lens h))
variable {ink : Inlay x Z} {ink' : Inlay y Z} {r' : Chest y Z}

include X Y in
theorem Sails.seeds (s : Sails h W ink ink') (bk : Backs W ink' r') :
    G.Seeds W ink r' := by
  intro t v wh
  have u : (t.reindex b.base).Valid y := G.valid X Y v
  let p : P.Band := ⟨_,fun _ => id,h.whole⟩
  refine ⟨_,_,G.has (X.buoySound v) ⟨p,t.strip p,v.holds,rfl⟩,fun z => ?_⟩
  have k := s p t v wh u z
  rwa [bk _ u wh z] at k
end

section
variable {S : Theme I} {x : Years K S}
variable {U : UFrame I} {F F' : Face} {m n : S.Records}
variable (X : Geo (x.harbor U F m)) (Y : Geo (x.harbor U F' n))
variable (G : Bridge (Bight.rise x U F m F' n))
variable {ink : Inlay (x.harbor U F m) Z} {ink' : Inlay (x.harbor U F' n) Z}
variable {r' : Recipe U (x.lamp n) Z}

include X Y in
theorem RiseSails.seeds (s : RiseSails W ink ink') (b : Backs W ink' r') :
    G.Seeds W ink r' := by
  intro t v wh
  have u : t.Valid (x.harbor U F' n) := G.valid X Y v
  obtain ⟨i,j⟩ := G.base _ (X.buoySound v)
  refine ⟨_,_,G.has (X.buoySound v) j,fun z => ?_⟩
  cases j with
  | climb e =>
    have k := s t v wh u e z
    rw [b t u wh z] at k
    exact (Bight.paints_id ..).mpr k
end

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
