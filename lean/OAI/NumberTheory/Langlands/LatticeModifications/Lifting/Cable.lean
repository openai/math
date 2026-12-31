module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Wire
public import OAI.NumberTheory.Langlands.Law.Ink.InkLift
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Cable palette

The wire category is defined by a bounded cost at all samples, so endpoint
expressions on its wires have a controlled energy budget (`Tame.term`).
Assuming a selection of samples giving thickness and wide-effacement
conditions, we obtain law-admitting lifts of letter actions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open Filter Topology ArithmeticIntersections Arith

variable {R : Arith} [Compatible R] {D : Ac.{0}} {I : Type}

/-- The input windows. The filter is for coarse bounds; selection of
stationary samples will take place later. -/
structure Cable (t : R.SlopeTilt) (S : ActionA D R.RatCat) (T : D) (F : I → AF D R.C) where
  looms : Looms F S
  pin : ℕ → Cut (view t F) T
  coin : Coin I
  base : Filter I
  light (n) : coin.Light base (pin n).ob

namespace Cable

variable {S : ActionA D R.RatCat} {T : D} {t : R.SlopeTilt} {F : I → AF D R.C}
    (c : Cable t S T F)

abbrev len := c.coin.len t

abbrev ref := Wire.deck c.looms (c.pin 0)

/-- Allow any arrow with bounded fault on reference wires. -/
abbrev wide := c.ref.approx c.len (.finite c.base)
abbrev W := c.wide.cat
abbrev raw := c.wide.incl

def mass (X : c.W) := Wire.mass (c.raw X)

abbrev toWire : AF c.W D := c.raw.seq (Wire.forget S T)
abbrev eva : I → AF c.W R.C := fun i => c.toWire.seq (F i)

/-- Panel at offset n. -/
abbrev deck (n : ℕ) : Panel (view t c.eva) :=
  (Wire.deck c.looms (c.pin n)).wide c.wide

abbrev input (n) (X : c.W) := (c.deck n).on X

def palette : Palette (view t c.eva) where
  basic {X} u := ∃ n, c.input n X = u
  hasZero := ⟨_,0,rfl⟩

theorem basic (n) (X : c.W) : c.palette.basic (c.input n X) := ⟨_,rfl⟩

/-- Letter cost bound at the initial pin. -/
def Allows (g : Mor T T) : Prop :=
  (Allow.finite c.base).holds ((c.pin 0).cost c.len (c.pin 0) g)

/-- Sample selection targets. -/
structure Selected (U : UFrame I) : Prop where
  follows : U.f ≤ c.base
  high : c.coin.High U.f
  rows {X : c.W} (u : Cut (view t c.eva) X) :
    c.palette.Row u → c.coin.Thick U.f u.ob (c.mass X)
  pinch (n) :
    ∃ m, c.pin m ≤ c.pin n ∧
      ∃ v : Cut (view t F) T, c.coin.Thin U.f v.ob ∧
        ∀ᶠ i in U.f, c.pin m i ≤ v i ∧ v i ≤ c.pin n i

variable {c} {U : UFrame I}

theorem Selected.collar (h : c.Selected U) : c.palette.Collar c.coin U.f := by
  rintro X _ ⟨n,rfl⟩
  obtain ⟨m,e,v,k,g⟩ := h.pinch n
  refine ⟨_, c.basic m X, Wire.deck_mono c.looms (c.raw X) e, ?_⟩
  let vp : Panel (view t c.eva) := (Wire.deck c.looms v).wide c.wide
  refine ⟨vp.on X, Wire.deck_thin c.looms v (c.raw X) k, ?_⟩
  filter_upwards [g] with i hi
  exact ⟨(Wire.label _).cut_mono _ t hi.1,(Wire.label _).cut_mono _ t hi.2⟩

variable (c)

theorem stable (hb : Batteries (beige (R := R))) (hs : S.Coherent) :
    Stable c.wide (Wire.action S T) :=
  (c.ref.network (fun Z => Wire.deck_route c.looms _ Z (c.light 0))).stable
    (Allow.finite_cushions _) hb (Wire.coherent _ _ hs)

variable {c}

abbrev spins (s : Stable c.wide (Wire.action S T)) : Looms c.eva s.action :=
  (Wire.looms c.looms).wide s

theorem Selected.flourishes (h : c.Selected U) (hon : Wire.Honest S T)
    (s : Stable c.wide (Wire.action S T)) :
    c.palette.Flourishes (spins s) c.mass c.coin U where
  high := h.high
  inv e := hon (c.raw.iso e)
  add X Y := Wire.mass_add (c.raw X) (c.raw Y)
  rows := h.rows
  collar := h.collar
  driven := by
    rintro X _ ⟨n,rfl⟩
    refine ⟨fun a => c.input n (s.action X a), ?_, fun a => .gen (c.basic _ _)⟩
    exact Route.wide (X := X) s
      ((Wire.deck_route c.looms _ _ (c.light n)).mono h.follows)

end Cable

/-- Property for Ink lifting. -/
structure Conservative {A B : Ac.{0}} (F : AF A B) : Prop where
  faithful : F.Faithful
  reflects : ∀ {X} (f : Mor X X), (F.map f).IsIso → f.IsIso

theorem Conservative.seq {A B C : Ac.{0}} {F : AF A B} {G : AF B C}
    (h : Conservative F) (k : Conservative G) : Conservative (F.seq G) where
  faithful := fun _ _ _ _ e => h.faithful (k.faithful e)
  reflects f e := h.reflects f (k.reflects _ e)

theorem Tags.conservative (p : Tags D) : Conservative p.forget where
  faithful := fun _ _ _ _ h => h
  reflects {X} _ h := (p.liftIso (X := X) (Y := X) h.iso).hom_isIso

theorem Panel.conservative {H : Ac.{0}} [Abel H] {F : I → AF D H}
    (p : Panel F) (l) (a) :
    Conservative (p.approx l a).incl where
  faithful := (p.approx l a).faithful
  reflects {X} f h := by
    have e : p.fault l h.iso.inv = p.fault l h.iso.hom := by
      funext i; rw [p.fault_inv, Panel.gap,sub_self,add_zero]
    let Q := p.approx l a
    have m : Q.allows h.iso.hom := Q.allows_incl f
    have n : Q.allows h.iso.inv := by
      change a.holds _
      rw [e]
      exact m
    exact (Q.iso (X := X) (Y := X) h.iso ⟨m,n⟩).hom_isIso

namespace Cable
variable {S : ActionA D R.RatCat} {T : D} {t : R.SlopeTilt} {F : I → AF D R.C}
    (c : Cable t S T F) (U : UFrame I)

abbrev layer := c.palette.panel.coarse c.len U

abbrev proj : AF (c.layer U).cat D :=
  (c.layer U).incl.seq (c.palette.wire.seq c.toWire)

theorem proj_conservative : Conservative (c.proj U) :=
  (Panel.conservative ..).seq ((Tags.conservative _).seq
    ((Panel.conservative ..).seq (Tags.conservative _)))

def coreWire : c.W :=
  c.wide.of (Wire.root S T)

def core : c.palette.cat :=
  c.palette.of (.gen (c.basic 0 c.coreWire))

def token : (c.layer U).cat :=
  (c.layer U).of c.core

variable {c U}

theorem letter (h : U.f ≤ c.base) (g : Mor T T) (hg : c.Allows g) :
    ∃ f : Mor (c.token U) (c.token U), (c.proj U).map f = g := by
  let x : Mor (Wire.root S T) (Wire.root S T) := (Wire.tags S T).arrow g
  have e : c.ref.fault c.len x = (c.pin 0).cost c.len (c.pin 0) g := by
    funext i
    unfold Panel.fault
    rw [Wire.deck_root]
    rfl
  have b : c.wide.allows x := by
    change (Allow.finite _).holds (c.ref.fault c.len x)
    rw [e]; exact hg
  let y : Mor c.core c.core := c.palette.tags.arrow (c.wide.arrow b)
  have a : (c.layer U).allows y := by
    obtain ⟨k,hk⟩ := b
    exact ⟨k,h hk⟩
  exact ⟨(c.layer U).arrow a,rfl⟩

open Law Double

/-- Lift a tuple admitting cable data. -/
theorem Selected.liftable
    [AllLengths R.RatCat] [Serre.Available.{0}] [Calc] [EnvelopeAPI] [AmplificationAPI]
    (h : c.Selected U) (hon : Wire.Honest S T)
    (hb : Batteries (beige (R := R))) (hs : S.Coherent)
    (j : JoinPrinciple R.RatCat)
    {ι : Type} (x : ι → Mor T T) (hx : ∀ i, c.Allows (x i)) :
    Ink.Liftable S.toBiAF x := by
  have s := c.stable hb hs
  obtain ⟨p,L,hL,m⟩ :=
    (h.flourishes hon s).finish (s.coherent (Wire.coherent _ _ hs)) hb j
  choose z e using fun i => letter h.follows _ (hx i)
  have r := c.proj_conservative U
  refine ⟨_,p.action, c.proj U, ⟨⟨fun _ _ => .refl _,?_⟩⟩, r.faithful, r.reflects, L,hL,
    c.token U,z,(m c.core).trans Wire.mass_root,?_⟩
  · intro _ _ _ _ f g
    exact (Mor.seq_aid _).trans (Mor.aid_seq _).symm
  · rw [← Fmt.pointed_map]
    exact congrArg Fmt.pointed (funext e)

end Cable

/-! ## Degree costs against a reference budget -/

open Asymptotics

def Allow.bigO (U : Filter I) (budget : I → ℝ) : Allow I where
  holds f := f =O[U] budget
  zero := isBigO_of_le _ (fun i => by simp)
  add := IsBigO.add
  mono {f g} hf h k := by
    apply IsBigO.trans _ k
    exact isBigO_of_le _ fun i => by
      rw [Real.norm_of_nonneg (hf i)]
      exact (h i).trans (le_abs_self _)

namespace Cable

variable {S : ActionA D R.RatCat} {T : D} {t : R.SlopeTilt} {F : I → AF D R.C}
    (c : Cable t S T F)

def center := (c.pin 0).size c.len

def error {X : c.W} (u : Cut (view t c.eva) X) (i) :=
  u.size c.len i - c.center i * c.mass X

structure Tame (b : I → ℝ) : Prop where
  inside n : c.pin n ≤ c.pin 0
  const : (fun _ => (1:ℝ)) =O[c.base] b
  spend n : ((c.pin n).size c.len - c.center) =O[c.base] b

namespace Tame

variable {c} {b : I → ℝ} (h : c.Tame b)
include h

theorem input (n) (X : c.W) : c.error (c.input n X) =O[c.base] b := by
  have m := ((Wire.deck_size c.looms _ (c.raw X) (c.light n)).isBigO_one ℝ).trans h.const
  have s := (h.spend n).const_mul_left (c.mass X)
  apply (m.add s).congr_left
  intro i
  change (c.input n X).size c.len i - (c.pin n).size c.len i * c.mass X +
    c.mass X * ((c.pin n).size c.len i - c.center i) =
      (c.input n X).size c.len i - c.center i * c.mass X
  ring

omit h in
theorem cost_swap {X : c.W} (u v : Cut (view t c.eva) X) (i) :
    u.cost c.len v (aid X) i =
      v.cost c.len u (aid X) i + (c.error u i - c.error v i) := by
  unfold error
  rw [sub_sub_sub_cancel_right]
  exact congrFun (Cut.cost_inv c.len v u (.refl X)) i

theorem close {X : c.W} {u : Cut (view t c.eva) X} (hu : c.palette.Term u) :
    Palette.Close c.len (.bigO c.base b) (c.deck 0) u := by
  refine c.palette.close _ _ _ ?_ ?_ hu
  · intro X Y f
    obtain ⟨k,hk⟩ := c.wide.allows_incl f
    change _ =O[c.base] b
    apply IsBigO.trans _ h.const
    refine isBigO_iff.mpr ⟨k, ?_⟩
    filter_upwards [hk] with i hi
    rw [Real.norm_of_nonneg (Cut.cost_nonneg ..), norm_one, mul_one]
    exact hi
  · rintro X _ ⟨n,rfl⟩
    have m : (c.input n X).Near c.len (.bigO c.base b) (c.input 0 X) (aid X) :=
      (Cut.along_aid.mpr (Wire.deck_mono c.looms (c.raw X) (h.inside n))).near ..
    exact ⟨m,(IsBigO.add m ((h.input 0 X).sub (h.input n X))).congr_left
      (fun i => (cost_swap ..).symm)⟩

theorem term {X : c.W} {u : Cut (view t c.eva) X} (hu : c.palette.Term u) :
    c.error u =O[c.base] b := by
  obtain ⟨p,q⟩ := h.close hu
  refine ((IsBigO.sub p q).add (h.input 0 X)).congr_left fun i => ?_
  change u.cost c.len (c.input 0 X) _ i - (c.input 0 X).cost _ u _ i + _ = _
  rw [cost_swap]
  ring

end Tame
end Cable
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
