module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rumble
public import OAI.NumberTheory.Langlands.DG.Graph.Ride
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Admits.Projection
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Passenger transport via lens-specialized seed arrows
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory
open DG PIT
open scoped Ac
variable {I J D : Type} [AddCommGroup D] {p : D → Prop}
    {K : Ac.{0}} [Tensor K]
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

variable {C : DGCat.{0}} [Stable C]

namespace Signal.Carry
variable {G H : Graph} {S : Signal G H} {X : G.Rep C.Obj} {Y : H.Rep C.Obj}
    (w : S.Carry X Y)

private abbrev ferry : G.Trace C.triCat.ac where
  obj c := Y.trace.obj (S.v c)
  say {c d} e := (w.iso c).inv ≫ X.map e ≫ (w.iso d).hom

omit [Abel N] [Measured N] in
private theorem aboard {r : G.Carriage N} {s : ActionA C.triCat.ac N}
    (h : r.Rides w.ferry s) : r.Rides X.trace s := by
  refine h.iso (fun c => acIso (w.iso c)) ?_
  intro c d e
  exact ((w.iso c).hom_inv_id_assoc (X.map e ≫ (w.iso d).hom)).symm

include w in
private theorem iso_peg {c d} (e : G.edge c d) (p : S.paths e) :
    (show Mor (Y.trace.obj (S.v c)) _ from S.peg Y e p).IsIso := by
  have := w.isIso e p
  exact (acIso (asIso (S.peg Y e p))).hom_isIso

end Signal.Carry

private theorem pass_square {A : Ac.{0}} (F : AF A A)
    {x y x₁ y₁ : A} (i : Mor (F x) x₁) (j : Mor (F y) y₁)
    {d : Mor x x} {d₁ : Mor x₁ x₁} {f n : Mor x y} {f₁ n₁ : Mor x₁ y₁}
    (iso : d.IsIso)
    (den : F.map d ≫ₐ i = i ≫ₐ d₁)
    (num : F.map n ≫ₐ j = i ≫ₐ n₁)
    (h : d ≫ₐ f = n) (k : d₁ ≫ₐ f₁ = n₁) :
    F.map f ≫ₐ j = i ≫ₐ f₁ := by
  apply (F.map_isIso iso).cancel_left.mp
  rw [raₐ% den, k, ← Mor.seq_assoc, ← AF.map_seq, h, num]

variable [Serre.Available.{0}] {x : Lot K I} {y : Lot K J}
    {b : x.U.Branch y.U} {P : Projector x y b} {h : P.Admits}
    {X : (x.core.seeds p).Rep C.Obj} {Y : (y.core.seeds p).Rep C.Obj}

namespace Signal.Carry
variable (w : (h.signal p).Carry X Y)
    {c d : x.core.V} {f : x.Arrow c.val d.val}

private theorem horizontal (s : P.Sale f) (t : D) :
    Y.trace.say (y.core.hor p (h.image c) (h.image c) s.den t) ≫ₐ
      (w.ferry.say (x.core.hor p c d f t) : _) =
    Y.trace.say (y.core.hor p (h.image c) (h.image d) s.num t) :=
  w.commute (x.core.hor p c d f t) s

private theorem vertical {t t'} (r : (relief p).edge t t') :
    w.ferry.say (x.core.ver p c r) = Y.trace.say (y.core.ver p (h.image c) r) :=
  (Mor.aid_seq (w.ferry.say _)).symm.trans (w.commute (x.core.ver p c r) ())

variable {k : AF N K} (M : x.Mount k) (V : y.Mount k)

omit [Tensor N] in
private theorem side_pass (s : P.Sale f) (t : D) (a : N) :
    Y.trace.say ((V.rumble p).edge
      (y.core.hor p (h.image c) (h.image c) s.den t) a) ≫ₐ
      (w.ferry.say ((M.rumble p).edge (x.core.hor p c d f t) a) : _) =
    Y.trace.say ((V.rumble p).edge
      (y.core.hor p (h.image c) (h.image d) s.num t) a) := by
  have q := w.horizontal (c := M.swing c a) (d := M.swing d a)
    (f := x.sideArrow M.free f (k a))
    (s.side M.free V.free (k a)) t
  rw [Projector.Sale.side_den] at q
  exact q

omit [Tensor N] in
private theorem side_vert {t t'} (r : (relief p).edge t t') (a : N) :
    w.ferry.say ((M.rumble p).edge (x.core.ver p c r) a) =
      Y.trace.say ((V.rumble p).edge (y.core.ver p (h.image c) r) a) :=
  w.vertical (c := M.swing c a) r

variable (id : ∀ (c : y.core.V) (t : D),
    Y.trace.say (y.core.hor p c c (y.oneArrow V.free c.val) t) = aid _)
include id

omit [Tensor N] in
private theorem push_pass (c : x.core.V) (t : D) {a a' : N} (u : Mor a a') :
    w.ferry.say ((M.rumble p).push (c,t) u) =
      Y.trace.say ((V.rumble p).push (h.image c,t) u) := by
  have q :=
    w.horizontal (c := M.swing c a) (d := M.swing c a')
      (f := x.sidePush M.free c.val (k.map u))
      (P.sell_push M.free V.free c.val (k.map u)) t
  refine Eq.trans (Mor.aid_seq _).symm ?_
  -- cancel by image of id
  exact (congrArg (· ≫ₐ w.ferry.say ((M.rumble p).push (c,t) u))
    (id (h.image (M.swing c a)) t).symm).trans q

include w in
theorem rides {s : ActionA C.triCat.ac N} (r : (V.rumble p).Rides Y.trace s) :
    (M.rumble p).Rides X.trace s := by
  obtain ⟨i,g,v⟩ := r
  apply w.aboard
  refine ⟨fun c a => i (h.vert p c) a, ?_, ?_⟩
  · intro _ _ e a
    cases e with
    | @horizontal c d f t =>
      obtain ⟨u⟩ := h.sale c d f
      exact pass_square (s.right a) (i (h.image c,t) a).hom (i (h.image d,t) a).hom
        (d := Y.trace.say (y.core.hor p (h.image c) (h.image c) u.den t))
        (w.iso_peg (x.core.hor p c d f t) u)
        (g (y.core.hor p (h.image c) (h.image c) u.den t) a)
        (g (y.core.hor p (h.image c) (h.image d) u.num t) a)
        (w.horizontal (c := c) (d := d) (f := f) u t)
        (w.side_pass M V (c := c) (d := d) (f := f) u t a)
    | vertical c q =>
      rw [w.vertical (c := c) q, w.side_vert M V (c := c) q a]
      exact g (y.core.ver p (h.image c) q) a
  · rintro ⟨c,t⟩ a a' u
    rw [w.push_pass M V id c t u]
    exact v (h.image c,t) u

end Signal.Carry
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
