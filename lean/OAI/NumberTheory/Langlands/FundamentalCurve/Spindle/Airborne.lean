module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.ClearStrict

/-!
# Straight flattening of ports
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open ArithmeticIntersections Filter Topology

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}

def AirOK (U : UFrame I) (X : I → Clear V R) :=
  (pathPlan U (Clear V R)).ok X

namespace AirOK
variable {X : I → Clear V R} (h : AirOK U X)

abbrev path := (pathPlan U (Clear V R)).seqObj X h

/-- Flattened wire. -/
@[instance_reducible] def fly : Clear (double U V) R := (flatHub U V R.N).g h.path

def lift (a : ∀ i, Port D (X i)) : Port D h.fly where
  c i := (a i.1).c i.2
  y i := (a i.1).y i.2
  tag i := (a i.1).tag i.2

def pivot : Pivot (flatHub U V R.G) (fun i => amber V R (X i)) (amber (double U V) R h.fly) :=
  ⟨h,IsoA.refl _⟩

omit [R.NeutralTensor] in
lemma of_seq (x : (pathPlan U (Clear V R)).Seq) :
    AirOK U (fun i => (pathPlan U (Clear V R)).eval i x) :=
  (pathPlan U (Clear V R)).ok_eval x

end AirOK

/-- Flattening equation (designed for dependent elimination). -/
inductive Airborne {X : I → Clear V R} (a : ∀ i, Port D (X i)) :
    {Y : Clear (double U V) R} → Port D Y → Prop
  | mk (h : AirOK U X) : Airborne a (h.lift a)

namespace Airborne

variable {X X' : I → Clear V R} {Y Y' : Clear (double U V) R}
variable {a : ∀ i, Port D (X i)} {b : Port D Y}
variable {a' : ∀ i, Port D (X' i)} {b' : Port D Y'}

lemma plus (h : Airborne a b) (k : Airborne a' b') :
    Airborne (fun i => (a i).plus (a' i)) (b.plus b') := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  exact .mk (AirOK.of_seq (bip h.path k.path))

lemma tensor (h : Airborne a b) (k : Airborne a' b') :
    Airborne (fun i => (a i).tensor (a' i)) (b.tensor b') := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  exact .mk (AirOK.of_seq (h.path ⊗ₒ k.path))

lemma col (h : Airborne a b) (c : Col) :
    Airborne (fun i => (a i).col c) (b.col c) := by
  induction c with
  | zero =>
    obtain ⟨h⟩ := h
    exact .mk (AirOK.of_seq 0)
  | one => exact h
  | plus _ _ p q => exact p.plus q

lemma word (w : Tree) {a : ∀ i, w.pos → Port D (X i)} {b : w.pos → Port D Y}
    (h : ∀ j, Airborne (fun i => a i j) (b j)) :
    Airborne (fun i => wordPort w (a i)) (wordPort w b) := by
  induction w with
  | leaf => exact h ()
  | pair _ _ p q =>
    rw [wordPort]
    exact tensor (p (fun j => h _)) (q (fun j => h _))

end Airborne

namespace AirOK
variable {X : I → Clear V R} (h : AirOK U X)

lemma pivot_sub (s : ∀ i j, Sb ((amber V R (X i)).rep j)) :
    h.pivot.cut (fun i => (rawPlan V R).sub (amber V R (X i)) (s i)) =
      (rawPlan (double U V) R).sub (amber (double U V) R h.fly) (fun i => s i.1 i.2) := by
  unfold Pivot.cut
  change (aid _).push _ = _
  rw [Mor.aid_push]
  let P := pathPlan U (Raw V R)
  refine (P.q_exact.seq_sub (U.rankedFlat (fun _ => V) (fun _ _ => R.G)) _).trans ?_
  exact U.rankedFlat_sub (fun _ => V) (fun _ _ => R.G) (P.q h.pivot.path) s

lemma pivot_clear (K : Sb (amber (double U V) R h.fly)) :
    ClearCut K ↔ ∃ L, h.pivot.cut L = K ∧ ∀ i, ClearCut (L i) := by
  simp only [clearCut_iff]
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨_,h.pivot_sub (fun i j => R.nGen.sub (s ⟨i,j⟩)),fun i => ⟨_,rfl⟩⟩
  · rintro ⟨L,rfl,c⟩
    choose s hs using c
    rw [← funext hs,h.pivot_sub]
    exact ⟨_,rfl⟩

variable {Z : I → Raw V R} {W : Raw (double U V) R}
  (p : Pivot (flatHub U V R.G) Z W)
  (e : ∀ i, IsoA (Z i) (amber V R (X i)))
  (f : IsoA W (amber (double U V) R h.fly))

lemma cut_comm (hp : p.e.IsRefl) (he : ∀ i, (e i).IsRefl) (hf : f.IsRefl) (L) :
    f.hom.push (p.cut L) = h.pivot.cut (fun i => (e i).hom.push (L i)) := by
  obtain ⟨rfl,rfl⟩ := hf
  obtain rfl : Z = (fun i => amber V R (X i)) :=
    funext fun i => (he i).choose
  have d : e = (fun _ => IsoA.refl _) :=
    funext fun i => (he i).unique (IsoA.isRefl_refl _)
  have c : p = h.pivot := by
    obtain ⟨_,e⟩ := p
    have eq : e = IsoA.refl _ := hp.unique (IsoA.isRefl_refl _)
    subst e
    rfl
  rw [c,d]
  simp only [IsoA.ofEq_rfl,IsoA.refl_hom,Mor.aid_push]

end AirOK

namespace Airborne

variable {X : I → Clear V R} {Y : Clear (double U V) R}
variable {a : ∀ i, Port D (X i)} {b : Port D Y}
variable {Z : I → Raw V R} {W : Raw (double U V) R}
  (p : Pivot (flatHub U V R.G) Z W)
  (e : ∀ i, IsoA (Z i) (amber V R (X i)))
  (f : IsoA W (amber (double U V) R Y))

lemma clear (h : Airborne a b) (hp : p.e.IsRefl) (he : ∀ i, (e i).IsRefl)
    (hf : f.IsRefl) (K : Sb W) :
    ClearCut (f.hom.push K) ↔
      ∃ L, p.cut L = K ∧ ∀ i, ClearCut ((e i).hom.push (L i)) := by
  obtain ⟨h⟩ := h
  rw [h.pivot_clear]
  have s : Function.Surjective (fun L : ∀ i, Sb (Z i) => fun i => (e i).hom.push (L i)) := by
    intro B
    exact ⟨fun i => (e i).sub.symm (B i), funext fun i => (e i).sub.apply_symm_apply _⟩
  rw [s.exists]
  have t : Function.Injective f.hom.push := f.sub.injective
  simp only [← h.cut_comm p e f hp he hf,t.eq_iff]

end Airborne

lemma AirOK.frost (D : R.wires.SubRightAct (TimeGroup G)) {X : I → Clear V R}
    (h : AirOK U X) (w : Tree) (c : Col) (K : Studio.cut (amber (double U V) R h.fly) w c) :
    ClearCut ((compare h.fly w c).hom.push K) ↔
      ∃ L, ((h.pivot.word w).col c).cut L = K ∧
        ∀ i, ClearCut ((compare (X i) w c).hom.push (L i)) := by
  have t := Airborne.word w (a := fun _ _ => Port.idle D _)
    (b := fun _ => Port.idle D _) (fun _ => .mk h)
  exact (t.col c).clear _ _ _
    (strict_flat_col (strict_flat_word (IsoA.isRefl_refl _) w) c)
    (fun _ => strict_compare ..) (strict_compare ..) _

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
