module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Foot

/-! # Initial intervals as subplates -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle
open scoped Matrix.Norms.Elementwise

def Plate.withChart (P : Plate) (c : Chart P.obj (Fin 2)) : Plate := Plate.of P.obj c

namespace Emb

variable {P Q : Plate} {f : P.obj → Q.obj} (h : Emb P Q f)
include h

lemma foot : Foot f := ⟨h.rank,h.inf⟩

lemma d T {x} (g : P.c.reg x) : Q.c.d T (f x) = P.c.d T x := by
  rw [Chart.d,Chart.d,h.degree x g]

lemma reg_top : Q.c.reg (f ⊤) := (h.reg _).mpr P.c.reg_top

lemma deg_top : Q.c.deg (f ⊤) = P.c.deg ⊤ := h.degree _ P.c.reg_top

variable (c : Chart Q.obj (Fin 2)) (ht : c.reg (f ⊤))

def withChart : Plate := P.withChart (h.foot.read c ht)

lemma with_emb : Emb (h.withChart c ht) (Q.withChart c) f where
  mono := h.mono
  rank := h.rank
  inf := h.inf
  onto := h.onto
  reg _ := Iff.rfl
  degree _ _ := rfl

end Emb
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
