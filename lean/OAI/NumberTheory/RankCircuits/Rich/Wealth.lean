module
public import OAI.NumberTheory.RankCircuits.Rich.Tokens
public import OAI.NumberTheory.RankCircuits.HX.Sub

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G}

/-- Validation of the large-domain rich family field of HX.
Use over petit families of wires. (No restriction on meaning of the
field on non-petit wires.) -/
class Wealth (C : HX G κ) : Prop where
  pull {I J : NSA.Obj.{3}} {a : I → κ.Wire} {x : ∀ i, C.Zone (a i)} (f : J → I) :
    Petit a → C.rplot x → IsInternal f → C.rplot (fun j => x (f j))
  split {I : NSA.Obj.{3}} {a : I → κ.Wire} {x : ∀ i, C.Zone (a i)} (p : IPred I) :
    Petit a →
    C.rplot (fun j : ISub p => x (ival j)) →
    C.rplot (fun j : ISub (otherSide p) => x (ival j)) → C.rplot x
  probe {P : Probe} {a : P → κ.Wire} {x : ∀ i, C.Zone (a i)} :
    Legal a → (C.rplot x ↔ Legal x)
  length {I : NSA.Obj.{3}} {P : Probe} {a : P → κ.Wire}
      (g : I → P) {x : ∀ i, C.Zone (a (g i))} :
    IsInternal g → Legal a → C.rplot x → TwoWay (fun i => (x i).dim)

  prod {I : NSA.Obj.{3}} {P : Probe} {a b : P → κ.Wire} (g : I → P)
      {x : ∀ i, C.Zone (a (g i))} {y : ∀ i, C.Zone (b (g i))} :
    IsInternal g → Legal a → Legal b → C.rplot x → C.rplot y →
    C.rplot (fun i => (x i).prod (y i))
  imageKer {I : NSA.Obj.{3}} {P : Probe} {a b : P → κ.Wire} (g : I → P)
      (f : ∀ p, κ.Arr (a p) (b p)) {x : ∀ i, C.Zone (a (g i))} :
    IsInternal g → Legal a → Legal b → Legal f → C.rplot x →
    C.rplot (fun i => (x i).image (f (g i))) ∧
    C.rplot (fun i => (x i).ker (f (g i)))
  pi {I : NSA.Obj.{3}} {P : Probe}
      {D : P → NSA.Obj.{0}} [∀ p, G.Small (D p)] {a : ∀ p, D p → κ.Wire}
      (g : I → P) (x : ∀ i k, C.Zone (a (g i) k)) :
    IsInternal g → Legal D → Legal a →
    (∀ {J : NSA.Obj.{3}} (u : J → I) (_ : IsInternal u)
       (k : ∀ j, D (g (u j))), Boxed k →
       C.rplot (fun j => x (u j) (k j))) →
    C.rplot (fun i => C.piZone (x i))

variable {C : HX G κ}

section
variable {I : NSA.Obj.{3}}

def rzoneSpace (C : HX G κ) : RSpace where
  carrier := Σ a, C.Zone a
  live x := Petit (fun i => (x i).1) ∧ (C.Wealth → C.rplot (fun i => (x i).2))
  pull f h hf := ⟨h.1.pull f hf, fun w => Wealth.pull f h.1 (h.2 w) hf⟩
  split p x h k :=
    have l := Petit.split (x := fun i => (x i).1) p h.1 k.1
    ⟨l, fun w => Wealth.split p l (h.2 w) (k.2 w)⟩

instance {a} : RLaw (C.Zone a) C.rzoneSpace := ⟨fun x => ⟨_,x⟩⟩

theorem rich_zone_iff [w : C.Wealth] {a : I → κ.Wire} {x : ∀ i, C.Zone (a i)} :
    Richly x ↔ Petit a ∧ C.rplot x := by
  refine ⟨fun h => ⟨h.live.1,h.live.2 w⟩, fun h => ⟨legal_fun fun P f hf => ?_,h.1,fun _ => h.2⟩⟩
  have := h.1.pull f hf.internal
  exact plot_iff_legal.mpr ((Wealth.probe this.legal).mp
    (Wealth.pull _ h.1 h.2 hf.internal))

instance {X : C.Obj} : RLaw X.Sub C.rzoneSpace := RLaw.pull Obj.Sub.zone

theorem rich_sub_iff {X : I → C.Obj} {x : ∀ i, (X i).Sub} :
    Richly x ↔ Richly (fun i => (x i).zone) :=
  ⟨fun h => ⟨h.legal,h.live⟩, fun h => ⟨h.legal,h.live⟩⟩

end

/-- Exact sparse compactness hypothesis. -/
class FullStock (C : HX G κ) : Prop extends C.Wealth where
  minted {P : Probe} (X : P → C.Obj) : Legal X → Minted (fun i => (X i).Sub)

theorem minted_sub [C.FullStock] {I : NSA.Obj} [Testable I] (X : I → C.Obj)
    (h : Legal X := by legal) : Minted (fun i => (X i).Sub) :=
  Minted.of_probe fun _ _ => FullStock.minted _ (by legal)

theorem stocked_sub [C.FullStock] {I : NSA.Obj} [Testable I] (X : I → C.Obj)
    (h : Legal X := by legal) : Stocked (fun i => (X i).Sub) :=
  (minted_sub X h).stocked

end OAI.NumberTheory.RankCircuits.HX
