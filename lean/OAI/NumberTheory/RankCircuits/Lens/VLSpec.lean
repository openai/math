/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.VL
public import OAI.NumberTheory.RankCircuits.Square.WC.Spec
public import OAI.NumberTheory.RankCircuits.Square.WC.Free

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Curve.Bundle

section

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
variable {X X' : C.Obj} {Y Y' : HPrime → H.Obj}

theorem barModel [H.Rolls] [W.Sound] [W.IsFree]
    (a : W.Bundle X Y) {p} (hp : p ∈ t.primes) :
    BarModel (G.res t.bar) (a.red p) where
  mono := a.red_mono hp
  top := a.red_top hp
  free := a.free_red hp

structure RadialSpec (a : W.Bundle X Y) (s : Slot) (p : HPrime)
    (P : RadialView X) (E : RadialView (Y p)) : Prop where
  cold : P.On s.a s.b
  hot : E.On s.a s.b
  spec_cut (x : ℝˢ) : a.Spec a p (P x) (E x)

namespace RadialSpec
variable {a : W.Bundle X Y} {b : W.Bundle X' Y'} {s : Slot} {p : HPrime}
variable {P : RadialView X} {E : RadialView (Y p)} {Q : RadialView X'} {F : RadialView (Y' p)}

theorem mem (h : a.RadialSpec s p P E) : p ∈ t.primes :=
  (h.spec_cut 0).mem

variable [W.Sound]

theorem spec_slice (h : a.RadialSpec s p P E) (x y : ℝˢ) :
    a.Spec a p (P.slice x y) (E.slice x y) :=
  (h.spec_cut y).sub (h.spec_cut x)

theorem radialModel [H.Rolls] [W.IsFree] (h : a.RadialSpec s p P E) :
    RadialModel (G.res t.bar) (a.red p) s P E where
  toBarModel := a.barModel h.mem
  cold := h.cold
  hot := h.hot
  slice x y := (h.spec_slice x y).red_image
  compl x y := ((a.spec_id h.mem).sub (h.spec_slice x y)).red_image

theorem prod (h : a.RadialSpec s p P E) (k : b.RadialSpec s p Q F) :
    (a ×ᵥ b).RadialSpec s p (P.prod Q) (E.prod F) where
  cold := h.cold.prod k.cold
  hot := h.hot.prod k.hot
  spec_cut x := (h.spec_cut x).prod (k.spec_cut x)

end RadialSpec
end

variable (z : Station)
variable {W : Curve z.C z.H z.roof}
variable {X X' : z.C.Obj} {Y Y' : HPrime → z.H.Obj}

/-- Local VL data on a bundle. Products preserve it. -/
structure VLSpec (a : W.Bundle X Y) (s : Slot) (p : HPrime) (θ : ℝˢ)
    (P : RadialView X) (v : z.mat → X ⟶ₕ X)
    (E : RadialView (Y p)) (f : ℕˢ → Y p ⟶ₕ Y p) : Prop
    extends VLShape z s p θ E f, a.RadialSpec s p P E where
  action : RadialAction z P v
  spec_power {i : ℕˢ} : z.d.Mod (z.fare p i) → a.Spec a p (v (z.powMat p i)) (f i)

namespace VLSpec
variable {z} {a : W.Bundle X Y} {b : W.Bundle X' Y'} {s : Slot} {p : HPrime} {θ : ℝˢ}
variable {P : RadialView X} {v : z.mat → X ⟶ₕ X}
variable {E : RadialView (Y p)} {f : ℕˢ → Y p ⟶ₕ Y p}
variable {Q : RadialView X'} {w : z.mat → X' ⟶ₕ X'}
variable {F : RadialView (Y' p)} {g : ℕˢ → Y' p ⟶ₕ Y' p}

theorem full (h : a.VLSpec z s p θ P v E f) :
    a.VLSpec z s p (s.t * p.log) P v E f :=
  { h with toVLShape := h.toVLShape.weaken h.error.2 le_rfl }

variable [W.Sound]

theorem vlModel [W.IsFree] (h : a.VLSpec z s p θ P v E f) :
    VLModel z s p θ P v (a.red p) E f where
  toVLShape := h.toVLShape
  toRadialModel := h.toRadialSpec.radialModel
  action := h.action
  power m := (h.spec_power m).red_image

theorem prod (h : a.VLSpec z s p θ P v E f) (k : b.VLSpec z s p θ Q w F g) :
    (a ×ᵥ b).VLSpec z s p θ
      (P.prod Q) (fun A => (v A).prod (w A))
      (E.prod F) (fun i => (f i).prod (g i)) where
  toVLShape := h.toVLShape.prod k.toVLShape
  toRadialSpec := h.toRadialSpec.prod k.toRadialSpec
  action := h.action.prod k.action
  spec_power m := (h.spec_power m).prod (k.spec_power m)

end VLSpec
end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
