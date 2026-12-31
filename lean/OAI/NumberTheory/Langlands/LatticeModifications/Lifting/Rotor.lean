module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Stride
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Options
public import OAI.NumberTheory.Langlands.EquivDefs
import Mathlib.Tactic.Linarith

/-!
# Slope heat

The adjunction gives particularly simple control in this heat
variant: the plus step commutes with push of cuts. Both steps
take respecting pairs of cuts to respecting pairs of cuts. After
a plus step, in the presence of the second marker, the next plus
step coincides with ordinary dilation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open Combinatorics.Langlands

open scoped Ac

open ArithmeticIntersections Arith Walk

variable {R : Arith} [Compatible R] {s : Stride R} {t : R.SlopeTilt}
    {T U X Y : R.C}

/-- An invertible stride, on an object where its marker is a unit. -/
structure Rotor (t : R.SlopeTilt) (s : Stride R) (T : R.C) : Prop where
  pos : 0 ≤ s.k
  eqv : s.B.IsEquiv
  iso : (s.j T).IsIso

namespace Stride

variable (s)

theorem ge : SlopeGE s.k (s.B X) ↔ SlopeGE 0 X := by
  rw [← R.call_eq_net_iff, ← R.call_eq_net_iff,
    show s.k = 0+s.k from (zero_add _).symm,s.call,net,net,s.rk,s.deg]
  ring_nf

theorem le : SlopeLE s.k (s.B X) ↔ SlopeLE 0 X := by
  rw [← R.call_eq_zero_iff, ← R.call_eq_zero_iff,
    show s.k = 0+s.k from (zero_add _).symm,s.call]

end Stride

namespace Rotor

open CategoryTheory.Langlands

variable (r : Rotor t s T)

/-- Turn an arrow using the marker. -/
def roll (x : Mor X T) : Mor (s.B X) T :=
  s.B.map x ≫ₐ r.iso.iso.inv

theorem roll_seq (x : Mor X T) :
    r.roll x ≫ₐ s.j T = s.B.map x := by
  change (_ ≫ₐ _) ≫ₐ r.iso.iso.hom = _
  rw [Mor.seq_assoc, IsoA.inv_hom,Mor.seq_aid]

theorem start (x : Mor X T) :
    s.j X ≫ₐ r.roll x = x := by
  rw [roll, ← Mor.seq_assoc,s.nat,Mor.seq_assoc]
  erw [r.iso.iso.hom_inv,Mor.seq_aid]

theorem roll_left (a : Mor X Y) (y : Mor Y T) :
    r.roll (a ≫ₐ y) = s.B.map a ≫ₐ r.roll y := by
  rw [roll,roll,AF.map_seq,Mor.seq_assoc]

theorem roll_right (q : Rotor t s U) (x : Mor X T) (f : Mor T U) :
    q.roll (x ≫ₐ f) = r.roll x ≫ₐ f := by
  refine q.iso.monic.cancel.mp ?_
  rw [q.roll_seq, Mor.seq_assoc,← s.nat, ← Mor.seq_assoc,r.roll_seq,AF.map_seq]

theorem roll_inj {x y : Mor X T} (h : r.roll x = r.roll y) : x = y := by
  rw [← r.start x, ← r.start y, h]

theorem unroll (x : Mor (s.B X) T) : ∃ y, r.roll y = x := by
  obtain ⟨y,h⟩ := r.eqv.full (x ≫ₐ s.j T)
  exact ⟨y,r.iso.monic.cancel.mp ((r.roll_seq _).trans h)⟩

include r in
theorem high (h : SlopeGE 0 X) : SlopeGE 0 (s.B X) :=
  (s.ge.mpr h).anti r.pos

theorem mono_of_roll (x : Mor X T) (h : (t.cut.map (r.roll x)).Monic) :
    (t.cut.map x).Monic := by
  refine (t.cut_monic _).mpr (R.signPair.low_iff.mpr fun Y hy f => ?_)
  refine x.ker.incl_monic.cancel.mp ?_
  rw [Mor.zero_seq]
  refine r.eqv.faithful ?_
  rw [AF.map_zero]
  refine t.cancel (r.high hy) h ?_
  have e : x.ker.incl ≫ₐ x = 0 := Mor.range_le_ker_iff.mp x.ker.range_incl.le
  rw [← r.roll_left,Mor.zero_seq,Mor.seq_assoc,e,Mor.seq_zero,
    roll,AF.map_zero,Mor.zero_seq]

def up (u : Sb (t.cut T)) := t.shadow (r.roll (t.out u))

theorem le_up (u) : u ≤ r.up u := by
  calc
    u = t.shadow (s.j _ ≫ₐ r.roll (t.out u)) := by rw [r.start,t.shadow_out]
    _ ≤ _ := by rw [AbTilt.shadow,AF.map_seq]; exact Mor.range_seq_le ..

/-- Down update: untwist the truncation at strike k. -/
theorem back (v : Sb (t.cut T)) :
    ∃ u a, a ≫ₐ t.out v = r.roll (t.out u) ∧ a.Monic ∧
      a.range = R.trunc s.k (t.window v) := by
  let p := R.trunc s.k (t.window v)
  obtain ⟨X,⟨e⟩⟩ := r.eqv.essSurj p.obj
  obtain ⟨x,h⟩ := r.unroll (e.hom ≫ₐ p.incl ≫ₐ t.out v)
  have m := r.mono_of_roll x (by
    rw [h, ← Mor.seq_assoc,AF.map_seq]
    exact (t.leftExact.map_monic (e.hom_monic.seq p.incl_monic)).seq (t.mono v))
  have hx : SlopeGE 0 X := s.ge.mp ((R.trunc_ge _ _).iso e.symm)
  obtain ⟨f,l⟩ := t.match_iso (t.high (t.shadow x)) hx (t.mono _) m (t.shadow_out _)
  let d := (s.B.iso f).trans e
  refine ⟨_,d.hom ≫ₐ p.incl,?_,d.hom_monic.seq p.incl_monic,?_⟩
  · rw [← l,r.roll_left,h,Mor.seq_assoc, IsoA.trans_hom,Mor.seq_assoc]
    rfl
  · rw [d.hom_epic.range_seq,p.range_incl]

def down (v) := (r.back v).choose

theorem adjoint (hx : SlopeGE 0 X) (x : Mor X T) (v) :
    t.shadow (r.roll x) ≤ v ↔ t.shadow x ≤ r.down v := by
  obtain ⟨a,e,m,l⟩ := (r.back v).choose_spec
  rw [t.through (r.high hx), t.through hx]
  constructor
  · rintro ⟨g,hg⟩
    have h : g.range ≤ a.range := (R.range_le_trunc g (s.ge.mpr hx)).trans_eq l.symm
    obtain ⟨b,k⟩ := r.eqv.full (m.lift _ h)
    refine ⟨b,r.roll_inj ?_⟩
    erw [r.roll_left,← e,← Mor.seq_assoc,k,Mor.Monic.lift_seq,hg]
  · rintro ⟨b,rfl⟩
    refine ⟨s.B.map b ≫ₐ a,?_⟩
    erw [r.roll_left,Mor.seq_assoc,e]
    rfl

def heat : Heat (Sb (t.cut T)) where
  up := r.up
  down := r.down
  gc u v := (r.adjoint (t.high u) _ v).trans (by rw [t.shadow_out])
  le_up := r.le_up

theorem up_shadow (hx : SlopeGE 0 X) (x : Mor X T) :
    r.up (t.shadow x) = t.shadow (r.roll x) :=
  eq_of_forall_ge_iff fun v => (r.heat.gc ..).trans (r.adjoint hx x v).symm

theorem up_push (q : Rotor t s U) (f : Mor T U) (u) :
    q.up ((t.cut.map f).push u) = (t.cut.map f).push (r.up u) := by
  have e := q.up_shadow (t.high u) (t.out u ≫ₐ f)
  rw [t.shadow_seq,t.shadow_out,r.roll_right,t.shadow_seq] at e
  exact e

theorem stable (q : Rotor t s U) (f : Mor T U) :
    r.heat.Stable q.heat ((t.cut.map f).Sends) where
  up {u _} h := Mor.sends_iff_push.mpr
    ((r.up_push q f u).symm.trans_le (q.heat.up_mono (Mor.sends_iff_push.mp h)))
  down {u _} h := Mor.sends_iff_push.mpr ((q.heat.gc ..).mp
    ((r.up_push q f _).trans_le
      (((t.cut.map f).push_mono (r.heat.gc.l_u_le u)).trans (Mor.sends_iff_push.mp h))))

theorem fall (v) : s.Fall v (r.down v) := by
  obtain ⟨a,e,m,l⟩ := (r.back v).choose_spec
  unfold down
  refine ⟨a,?_,m,?_,?_⟩
  · rw [Stride.Across, ← Mor.seq_assoc,e,r.roll_seq]
  · exact SlopeGE.epi (t.high v) a.range.proj_epic
  · rw [l]
    exact (R.trunc_lt _ _).le

theorem rise (u) : s.Rise u (r.up u) := by
  let i := s.B.map (t.out u).ker.incl
  have m : i.Monic := s.exact.map_monic (Sb.incl_monic _)
  have e : ExactA i (r.roll (t.out u)) :=
    (ExactA.seq_mono r.iso.iso.inv_monic).mpr
      (s.exact.map_exact (t.out u).exact_ker)
  obtain ⟨k,h,z⟩ := t.window_short m e (u := r.up u) rfl
  have l : (R.signPair.into (s.B (t.window u))).IsIso :=
    R.signPair.isIso_incl (r.high (t.high u))
  let a := l.iso.inv ≫ₐ k
  have sh := z.of_iso (.refl _) l.iso (.refl _)
    (f' := _ ≫ₐ l.iso.hom) (Mor.aid_seq _).symm (g' := a)
    ((Mor.seq_aid _).trans (l.iso.hom_inv_seq _).symm)
  let d := sh.monic.iso a.ker.incl_monic (sh.exact.range.trans a.ker.range_incl.symm)
  refine ⟨a,?_,sh.epic,?_,?_⟩
  · have q : a ≫ₐ t.out (r.up u) = r.roll (t.out u) := by
      unfold a
      rw [Mor.seq_assoc,h]
      exact l.iso.inv_hom_seq _
    rw [Stride.Across,← Mor.seq_assoc,q,r.roll_seq]
  · exact SlopeGE.iso (R.signPair.part_high _) d
  · exact ((s.le.mpr (SlopeLT.le (t.low u))).sub R.signPair.into_monic).iso d

theorem up_high (u) : SlopeGE s.k (t.window (r.up u)) := by
  obtain ⟨_,_,e,_⟩ := r.rise u
  exact (s.ge.mpr (t.high u)).epi e

end Rotor

def sizeFn {C : Ac} [Abel C] (l : Length C ℝ) (X : C) : RankFn (Sb X) :=
  .ofFn l.sb l.sb_mono l.modular

abbrev weight (t : R.SlopeTilt) (T : R.C) := sizeFn t.length (t.cut T)

def Stride.step (s : Stride R) (u : Sb (t.cut T)) := s.k * R.rk (t.window u)

namespace Rotor
variable (r : Rotor t s T)

theorem up_gain (u) :
    let v := r.up u
    let d := t.length.sb v - t.length.sb u
    s.step v ≤ d ∧ d ≤ s.step u := by
  obtain ⟨a,_,h,p,k⟩ := r.rise u
  have sh : ShortExactA a.ker.incl a :=
    ⟨a.ker.incl_monic,a.exact_ker,h⟩
  have d := R.deg_exact sh
  rw [s.deg,t.window_degree,t.window_degree] at d
  have z := R.rk_exact sh
  rw [s.rk] at z
  have m := p.net_nonneg
  have n := k.net_nonpos
  unfold net at m n
  dsimp only [Stride.step]
  constructor <;> linarith only [m,n,d,congrArg (s.k * ·) z]

theorem down_gain (u) :
    let v := r.down u
    let d := t.length.sb u - t.length.sb v
    s.step v ≤ d ∧ d ≤ s.step u := by
  obtain ⟨a,_,h,p,k⟩ := r.fall u
  have sh : ShortExactA a a.range.proj :=
    ⟨h,a.exact_range,a.range.proj_epic⟩
  have d := R.deg_exact sh
  rw [s.deg,t.window_degree,t.window_degree] at d
  have z := R.rk_exact sh
  rw [s.rk] at z
  have m := p.net_nonneg
  have n := k.net_nonpos
  unfold net at m n
  dsimp only [Stride.step]
  constructor <;> linarith only [m,n,d,congrArg (s.k * ·) z]

theorem active : r.heat.Active (weight t T) s.step where
  nonneg _ := mul_nonneg r.pos (R.rk_nonneg _)
  up u := (r.up_gain u).2
  down u := (r.down_gain u).2
  le_up u := (r.up_gain u).1
  le_down u := (r.down_gain u).1

end Rotor

abbrev shift (t : R.SlopeTilt) (e : IsoA T T) := (t.cut.iso e).sub

namespace Rotor
variable (r : Rotor t s T)

/-- Expansion by a shift, on k-high windows. -/
def Expands (e : IsoA T T) : Prop :=
  ∀ u, SlopeGE s.k (t.window u) → r.up u = u ⊔ shift t e u

/-- Turnover of a second marker. -/
theorem turn {x : Mor X T} (a : Mor T T) (p : Mor X (s.B X))
    (h : p ≫ₐ s.B.map x = x ≫ₐ a ≫ₐ s.j T) :
    p ≫ₐ r.roll x = x ≫ₐ a :=
  r.iso.monic.cancel.mp (by rw [Mor.seq_assoc, r.roll_seq,h,Mor.seq_assoc])

theorem expands_of (e : IsoA T T)
    (h : ∀ {X : R.C} (x : Mor X T), SlopeGE s.k X → ∃ p,
      p ≫ₐ s.B.map x = x ≫ₐ e.hom ≫ₐ s.j T ∧
      t.shadow (s.j X) ⊔ t.shadow p = ⊤) :
    r.Expands e := by
  intro u hu
  obtain ⟨p,a,b⟩ := h (t.out u) hu
  let f := r.roll (t.out u)
  calc
    r.up u = (t.cut.map f).push ⊤ := (Mor.push_top _).symm
    _ = t.shadow (s.j _ ≫ₐ f) ⊔ t.shadow (p ≫ₐ f) := by
      rw [← b,Mor.push_sup,t.shadow_seq,t.shadow_seq]
    _ = _ := by rw [r.start,r.turn _ p a,t.shadow_seq,t.shadow_out]; rfl

variable {r} {e : IsoA T T}

theorem Expands.linked (h : r.Expands e) :
    r.heat.Linked (shift t e) where
  comm u := r.up_push r e.hom u
  two u := h _ (r.up_high u)

end Rotor
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
