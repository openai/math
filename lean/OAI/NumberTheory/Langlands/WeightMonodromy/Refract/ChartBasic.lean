module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Realize
public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Charts for the crystalline period rank theorem

Split a Witt register's cell horizontally into windows along
successive microbands, with each such summand identified with
the scalar-register cell by restriction to scalars.
-/

open OAI.NumberTheory.Langlands.WeightMonodromy

attribute [local instance] MT.Bank.Radial.control MT.Bank.Radial.split

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract

open WeightMonodromy.MT WeightMonodromy.WChip EN
open scoped Ac

/-- In negative-log-radius coordinates: shell with base offset
`i`, shifted into stage-2m coordinates. Temperature max(0,h);
all angles. -/
def micro (p m : ℕ) (t : ℝ) (i : ℕ) (h : ℝ) : Image :=
  shiftTo p (2*m) (flat p (t+i*Real.log p) h)

variable [Env] {B : Bank} [B.Radial] {p : ℕ} [Fact p.Prime]
local notation "S" => B.geo.socket

structure Chart (O : Optic B p .base) (A : Sample p 1) (m d : ℕ) (t : ℝ) where
  basis : IsoA (bipro fun _ : Fin d => (S).cell (Z p m)) ((S).cell (Stack p m A))
  section_eq (i : Fin d) :
    bipro.incl _ i ≫ₐ basis.hom ≫ₐ (S).castMap (scalar A m).toAddMonoidHom = aid _
  band (i : Fin d) (h : ℝ) (fit : WFit .base A m (micro p m t i h)) :
    (((S).W.eval h).map (bipro.incl _ i ≫ₐ basis.hom)).range =
      aux O A m h (micro p m t i h)

namespace Chart

/-- Assemble a ring action on a biproduct. -/
def combine {D : Ac} {Y : D} {ι : Type*} [Finite ι] {X : ι → D} {R : Type*} [Ring R]
    (e : IsoA (bipro X) Y) (r : ∀ i, R →+* Mor (X i) (X i)) : R →+* Mor Y Y where
  toFun x := e.inv ≫ₐ bipro.map (fun i => r i x) ≫ₐ e.hom
  map_zero' := e.hom_isIso.cancel_left.mp (bipro.ext_out fun i => by simp)
  map_one' := e.hom_isIso.cancel_left.mp (bipro.ext_out fun i => by simp [Mor.one_def])
  map_add' _ _ := e.hom_isIso.cancel_left.mp (bipro.ext_out fun i => by
    simp [Mor.add_seq, Mor.seq_add])
  map_mul' _ _ := e.hom_isIso.cancel_left.mp (bipro.ext_out fun i => by simp [Mor.mul_def])

variable [WChip.Theorem] {O : Optic B p .base} [O.Radial] {A : Sample p 1} {m d : ℕ} {t : ℝ}
variable (P : Chart O A m d t) (span : ℕ)

/-- Action on a Witt register. On each band it is the scalar
chip action, using base microband index reduced modulo span. -/
def act : AinfC p →+* Mor ((S).cell (Stack p m A)) ((S).cell (Stack p m A)) :=
  combine P.basis fun i => (O.chip (t + (i.val % span : ℕ)*Real.log p)).act (Z p m)

theorem act_apply (x : AinfC p) :
    P.act span x = P.basis.inv ≫ₐ bipro.map (fun i : Fin d =>
      (O.chip (t + (i.val % span : ℕ)*Real.log p)).act (Z p m) x) ≫ₐ P.basis.hom :=
  rfl

end Chart

namespace Chart

def rot {A C : Sample p 1} (hac : A ≤ C) (m a : ℕ) : Stack p m A →+ Stack p m C :=
  ((Stack.map p m (Sample.incl hac)).comp
    (Stack.map p m (iterateFrobenius A p a))).toAddMonoidHom

variable [WChip.Theorem] {O : Optic B p .base} [O.Radial]
variable {A C : Sample p 1} {m d : ℕ} {t : ℝ}

local notation "E" => B.geo.socket.W.eval

/-- Reading as scalar action on a microband. Under restriction along Frobenius
to the subregister, the microband is identified with a chart summand and the
entry action with `act`. For microband index r, rotate by Frobenius power a,
so that the summand index is i=r+a, with r=i % span.
-/
structure Reading (P : Chart O A m d t)
    (hac : A ≤ C) (span : ℕ) (i : Fin d) (r a : ℕ) (h : ℝ) : Prop where
  push : ((S).castAt h (rot hac m a)).push (aux O C m h (micro p m t r h)) =
    ((E h).map (bipro.incl _ i ≫ₐ P.basis.hom)).range
  monic : ((aux O C m h (micro p m t r h)).incl ≫ₐ (S).castAt h (rot hac m a)).Monic
  action (x : AinfC p) (b : Stack p m C) (hb : Stack.map p m C.embed b = proj p m (2*m) x) :
    (aux O C m h (micro p m t r h)).incl ≫ₐ (S).castAt h (AddMonoidHom.mulLeft b) ≫ₐ
      (S).castAt h (rot hac m a) =
    (aux O C m h (micro p m t r h)).incl ≫ₐ (S).castAt h (rot hac m a) ≫ₐ
      (E h).map (P.act span x)

end Chart

/-- The splitting and scalar-action correspondence for windows. -/
structure ChartLaw [WChip.Theorem] (O : Optic B p .base) [O.Radial] : Prop where
  make (A : Sample p 1) (m d : ℕ) (t : ℝ) (hd : 0 < d)
    (card : Nat.card A = p^d) (width : A.width = d * Real.log p)
    (frob : ∀ x : A, x^(p^d) = x) : Nonempty (Chart O A m d t)
  reading {A C : Sample p 1} {m d : ℕ} {t : ℝ}
    (P : Chart O A m d t) (hac : A ≤ C) (span : ℕ) (i : Fin d) {r a : ℕ}
    (hr : i.val % span = r) (ha : i.val = r + a)
    {h : ℝ} (hh : 0 ≤ h) (he : h * Real.exp (-t) ≤ Real.log p) :
    P.Reading hac span i r a h
  fit (C : Sample p 1) (m r : ℕ) {t h : ℝ} (hh : 0 ≤ h)
    (he : h * Real.exp (-t) ≤ Real.log p) :
    WFit .base C m (micro p m t r h)

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract
