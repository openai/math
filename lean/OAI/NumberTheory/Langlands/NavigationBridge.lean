module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Navigation
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.BridgeCases
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Duty
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Navigation from the Era hypotheses
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission _root_.Filter
open scoped Ac

open Projector
variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b} {u : P.Band}
variable {a : Batch x.M.N} {a' : Batch y.M.N}
variable {q : Qty} {w : I → Qty} {d : I → Marker} {c : ℝ}

private theorem Shadow.core_ship (t : Shadow u a a') (X : Geo x)
    (s : Ship x q a w d c) : Ship x q t.core w d c := by
  have h : Follow x.hedge.st x.hedge.st id :=
    ⟨tendsto_id, .of_forall fun _ => le_rfl, le_rfl, rfl, le_rfl, rfl⟩
  have r : Reprint x.U id a t.core := t.ev.mono fun _ e => e.subset
  obtain ⟨c',s'⟩ := X.exists_ship (h.clear r s.marked.toClear)
    (h.regular r s.marked.regular)
    (h.badge r s.marked.allowed s.marked.badge)
    s.white (t.core_holds (X.holds s))
  have e := (len _).iso (t.iso (X.holds s))
  rw [mul_right_cancel₀ (X.pos s.white).ne'
    ((X.worth.price s).symm.trans (e.trans (X.worth.price s')))]
  exact s'

variable {Z : Type} [GeneralizedBooleanAlgebra Z]

private theorem Shadow.paint {hp : P.Plugged} (t : Shadow u a a') (X : Geo x)
    {r : Recipe x.U x.v.lamp Z} {W fee}
    (good : Recipe.Good x.hedge.st r W fee)
    {r' : Recipe y.U y.v.lamp Z} (cross : Cross hp W r r')
    (wh : W q) (s : Ship x q a w d c) (h : Holds x a) (z) :
    Paints hp.flash.left (Flash.right b y.H) (t.compare hp h) (r.k q a z) (r'.k q a' z) := by
  have s' := t.core_ship X s
  have g : (t.iso h).hom.push (r.k q a z) = r.k q t.core z := by
    apply congrFun (revenue_eq ((revenue_push (t.iso h)).mp (good.earns wh s))
      (good.earns wh s') _) z
    exact good.sends wh s wh s' le_rfl (.of_forall fun _ => le_rfl) (t.go.tape x.v.mask)
  change (hp.flash.left.map (t.iso h).hom ≫ₐ _).push _ = _
  rw [Mor.seq_push, ← hp.flash.left_scales.exact.sub_push, g]
  exact cross t.strip wh s' _ z

private theorem Shadow.ship {hp : P.Plugged} (t : Shadow u a a') (X : Geo x) (Y : Geo y)
    (G : Bridge (Bight.lens hp)) (s : Ship x q a w d c) :
    Ship y q a' (w ∘ b.base) (d ∘ b.base) (c * X.rate Y q) := by
  have s' := t.core_ship X s
  exact G.ship X Y s' (G.has (X.sound s') ⟨_,t.strip,X.holds s',rfl⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications
open PIT Cuisine Tide Supply Emission _root_.Filter
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records}
variable {J : Type} {T : Theme J} {y : Years K T} {n : T.Records}
variable {V : UFrame J} {q : y.Buttons}
variable {b : U.Branch V} {k : Calendar x b y}

public theorem navigation (hx : Primed U p s F m) (hy : Primed V q s F n)
    (e : k.Match m n) (hp : (k.harbor F m n).Plugged) : Navigation hp := by
  obtain ⟨G⟩ := bridge_lens hx hy e hp
  refine {
    valid := fun _ => G.valid hx.geo hy.geo
    spans := hx.wide
    holds := by
      rintro _ _ ⟨_,_,_,h⟩
      exact hx.geo.holds h
    admits := by
      rintro _ _ _ _ t ⟨_,_,_,h⟩
      exact ⟨_,_,_,t.ship hx.geo hy.geo G h⟩
    sees := ?_ }
  rintro _ _ _ _ _ ⟨⟨_,good⟩,cross⟩ _ _ _ _ t ⟨_,_,_,h⟩ wh z
  exact t.paint hx.geo good cross wh h (hx.geo.holds h) z

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
