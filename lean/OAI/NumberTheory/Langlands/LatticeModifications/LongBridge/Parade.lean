module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Display.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Charge
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Cabin.Echo
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Prism.Bars

/-! Closing year's lower parade: film tracks connected by tapestry. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac
open PIT Rees

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Machine I} {p : Lamps B} {d : WheelDial U p}
variable {V : Type} {E : V → V → Type} {A : Type} [GeneralizedBooleanAlgebra A]
  {μ : A → ℝ} {Ω : A}

structure Parade (E : V → V → Type) (A : Type) (d : WheelDial U p) where
  packet : V → Batch B.N
  chest (v) : Chest A d (packet v)
  tape {v w} : E v w → Tape B (packet v) (packet w)
  echo {v w} : E v w → Mor (chest v).prism.X (chest w).prism.X

namespace Parade

variable (P : Parade E A d)

abbrev pi (v : V) := (P.chest v).prism

abbrev film : Track E (wheel U p).world where
  obj v := (P.pi v).X
  map := P.echo

abbrev loom : Track E (wheel U p).world where
  obj v := wire U p (P.packet v)
  map e := wireMap U p (P.tape e)

abbrev purse : Track E (till U p).C where
  obj v := (P.chest v).cash
  map e := Chest.map _ _ (P.tape e)

abbrev lane := Display (lamp U p) P.film

def slip (x : ℝ) : P.film.Hom P.film where
  app _ := d.τ x _
  natural _ := (d.natural ..).symm

abbrev Steps (h : ℚ) := Set.Ioc (0 : ℚ) h

abbrev roll (Ω : A) (h : ℚ) (j : Steps h) : Track E (till U p).C where
  obj v := (P.chest v).delta Ω j
  map e := Chest.deltaMap Ω j _ _ (P.tape e)

structure Marches (μ : A → ℝ) (Ω : A) (h : ℚ) : Prop where
  pos : 0 < h
  ready (v) (j : Steps h) : (P.chest v).Ready μ j
  earns {v w} (e : E v w) : (P.chest v).Earns (P.chest w) (P.tape e)
  echoes {v w} (e : E v w) :
    Cabin.Echo (P.chest v).cabin (P.chest w).cabin (P.loom.map e) (P.echo e)
  natural {v w} (e : E v w) (j : Steps h) (a) :
    P.purse.map e ≫ₐ (P.chest w).beta Ω j a =
      (P.chest v).beta Ω j a ≫ₐ (P.roll Ω h j).map e
  lease {v w} (e : E v w) (j : Steps h) :
    Prism.Lease (P.pi v) (P.pi w) Ω j (P.echo e)

namespace Marches

variable {P} {h : ℚ} (m : P.Marches μ Ω h)
include m

abbrev top : Steps h := ⟨h,m.pos,le_rfl⟩

lemma live (v) : (P.chest v).Live := (m.ready v m.top).toLive

lemma wp (_v : V) : 0 ≤ d.W := (m.live _v).flat.valid.pos.le

lemma fenced (v) (j : Steps h) : (P.pi v).Fenced μ j :=
  (m.ready v j).prism_ready.fenced

lemma line (v a) : (P.pi v).Line a := (m.fenced v m.top).line a

end Marches

end Parade
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
