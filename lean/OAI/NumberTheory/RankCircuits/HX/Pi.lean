/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Licit
public import OAI.NumberTheory.RankCircuits.HX.Hom
public import OAI.NumberTheory.RankCircuits.NSA.Select

/-!
# Hyperproducts
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {A B D : kx.Wire}

variable {I : NSA.Obj.{0}}


namespace Pin

variable {W : I → kx.Wire}

def eval (x : C.Pin s (Knobs.pi W)) (i : I) : C.Pin s (W i) :=
  C.act (Knobs.eval W i) x

@[legal] theorem legal_eval : Legal (fun (I : NSA.Obj) [kx.Ar I] => @eval G kx C s I) := by unfold eval; legal

@[simp] theorem act_eval (x : C.Pin s (Knobs.pi W)) (i : I) :
    C.act (Knobs.eval W i) x = x.eval i := rfl

variable (x y : C.Pin s (Knobs.pi W)) (i : I)
@[simp] theorem eval_zero : (0 : C.Pin s (Knobs.pi W)).eval i = 0 := act_zero _
@[simp] theorem eval_add : (x+y).eval i = x.eval i + y.eval i := C.act_add ..
@[simp] theorem eval_neg : (-x).eval i = -x.eval i := act_neg ..
@[simp] theorem eval_sub : (x-y).eval i = x.eval i - y.eval i := act_sub ..

variable [s.q.Small I]

def pi (p : ∀ i, C.Pin s (W i)) : C.Pin s (Knobs.pi W) := C.tuple p
@[legal] theorem legal_pi : Legal (@pi G kx C s) := by unfold pi; legal

@[simp] theorem eval_pi {p : ∀ i, C.Pin s (W i)}
    (hW : Legal W := by legal) (hp : Legal p := by legal) :
    (pi p).eval i = p i := C.tuple_eval hW hp i

theorem pi_ext {x y : C.Pin s (Knobs.pi W)}
    (h : ∀ i, x.eval i = y.eval i) (hW : Legal W := by legal) : x = y :=
  C.tuple_ext hW _ _ h


@[simp] theorem pi_eta (hW : Legal W := by legal) : pi (fun i => x.eval i) = x := by
  refine pi_ext ?_
  have := s.small I
  simp (disch := licit)

@[simp] theorem pi_zero (hW : Legal W := by legal) :
    pi (fun i => (0 : C.Pin s (W i))) = 0 := by
  refine pi_ext ?_
  simp (disch := licit)

end Pin

namespace Zone
open Classical

variable [G.Small I] {W : I → kx.Wire}

/-- Product zone. -/
def pi (U : ∀ i, C.Zone (W i)) : C.Zone (Knobs.pi W) :=
  if Legal W ∧ Legal U then C.piZone U else ⊥

@[legal] theorem legal_pi : Legal (@pi G kx C) := by
  legal_intro T I hI _m _hm W hW U hU
  simp only [pi, ite_eq_left (And.intro (hW.legal _) (hU.legal _))]
  legal

variable {U V : ∀ i, C.Zone (W i)}

@[simp] theorem mem_pi [s.q.Small I] {x : C.Pin s (Knobs.pi W)}
    (hW : Legal W := by legal) (hU : Legal U := by legal) :
    x ∈ₕ pi U ↔ ∀ i, x.eval i ∈ₕ U i := by
  rw [pi, ite_eq_left ⟨hW,hU⟩]
  exact C.repr_pi hW hU x

theorem image_eval_pi_le (U : ∀ i, C.Zone (W i)) (i : I) :
    (pi U).image (Knobs.eval W i) ≤ U i := by
  rw [image_le_iff]
  intro x hx
  by_cases h : Legal W ∧ Legal U
  · exact (mem_pi h.1 h.2).mp hx i
  rw [pi, ite_eq_right h, mem_bot] at hx
  simp [hx]


theorem eval_mem {x : C.Pin s (Knobs.pi W)} (h : x ∈ₕ pi U) (i : I) :
    x.eval i ∈ₕ U i :=
  image_eval_pi_le U i (act_mem_image _ h)

theorem pi_mono (h : ∀ i, U i ≤ V i)
    (hW : Legal W := by legal) (hV : Legal V := by legal) :
    pi U ≤ pi V := by
  rw [le_iff]
  intro x hx
  rw [mem_pi]
  exact fun i => h i (eval_mem hx i)

@[simp] theorem pi_bot :
    pi (fun i => (⊥ : C.Zone (W i))) = ⊥ := by
  by_cases hW : Legal W
  · ext x
    rw [mem_bot,mem_pi]
    simp only [mem_bot]
    exact ⟨fun h => Pin.pi_ext (fun i => by simp [h]), fun h => by simp [h]⟩
  simp [pi,hW]

end Zone

variable [G.Small I]

namespace Obj
open Classical

def piNum (X : I → C.Obj) : C.Zone (Knobs.pi fun i => (X i).wire) :=
  if Legal X then Zone.pi (fun i => (X i).num)
  else Zone.pi (fun i => (X i).den)

@[legal] theorem legal_piNum : Legal (@piNum G kx C) := by
  legal_intro T I hI _m _hm X hX
  simp only [piNum,ite_eq_left (hX.legal _)]
  legal


/-- Hyperproduct, notation `Πₕ i, X i`. Arity small at the finest
precision; also need small at `s` to observe product semantics at `s`.
The operation is total, but intended for legal families. -/
abbrev pi (X : I → C.Obj) : C.Obj where
  wire := Knobs.pi fun i => (X i).wire
  den := Zone.pi fun i => (X i).den
  num := piNum X
  le := by
    by_cases hX : Legal X
    · rw [piNum,ite_eq_left hX]
      exact Zone.pi_mono (fun i => (X i).le)
    rw [piNum,ite_eq_right hX]

@[legal] theorem legal_pi : Legal (@pi G kx C) := by unfold pi; legal

end Obj


scoped notation3 "Πₕ " (...) ", " r:(scoped f => Obj.pi f) => r

variable {X : I → C.Obj}

namespace Obj

theorem pi_wire :
    (Πₕ i, X i).wire = Knobs.pi fun i => (X i).wire := rfl

theorem pi_den :
    (Πₕ i, X i).den = Zone.pi fun i => (X i).den := rfl

theorem pi_num (hX : Legal X := by legal) :
    (Πₕ i, X i).num = Zone.pi fun i => (X i).num :=
  ite_eq_left hX

theorem pi_num_not (hX : ¬ Legal X) :
    (Πₕ i, X i).num = (Πₕ i, X i).den :=
  ite_eq_right hX

end Obj

theorem Descends.eval (X : I → C.Obj) (i : I) :
    Descends (Πₕ i, X i) (X i) (Knobs.eval (fun i => (X i).wire) i) := by
  constructor
  · by_cases hX : Legal X
    · rw [Obj.pi_num]
      exact Zone.image_eval_pi_le ..
    rw [Obj.pi_num_not hX,Obj.pi_den]
    exact (Zone.image_eval_pi_le ..).trans (X i).le
  · rw [Obj.pi_den]
    exact Zone.image_eval_pi_le ..

def Hom.eval (X : I → C.Obj) (i : I) : (Πₕ i, X i) ⟶ₕ X i :=
  (Descends.eval X i).hom

@[legal] theorem Hom.legal_eval : Legal (@Hom.eval G kx C) := by unfold Hom.eval; legal

namespace Obj.El

def eval (x : (Πₕ i, X i).El s) (i : I) : (X i).El s :=
  Hom.eval X i x

@[legal] theorem legal_eval : Legal (@eval G kx C s) := by unfold eval; legal


@[simp] theorem _root_.OAI.NumberTheory.RankCircuits.HX.Hom.eval_apply
    (x : (Πₕ i, X i).El s) (i : I) :
    Hom.eval X i x = x.eval i := rfl

section
variable (x y : (Πₕ i, X i).El s) (i : I)

@[simp] theorem eval_zero : (0 : (Πₕ i, X i).El s).eval i = 0 := Hom.apply_zero _
@[simp] theorem eval_add : (x+y).eval i = x.eval i + y.eval i := Hom.apply_add ..
@[simp] theorem eval_neg : (-x).eval i = -x.eval i := Hom.apply_neg ..
@[simp] theorem eval_sub : (x-y).eval i = x.eval i - y.eval i := Hom.apply_sub ..

@[simp] theorem eval_view (p : C.Pin s (Πₕ i, X i).wire) (hp : p ∈ₕ (Πₕ i, X i).num) :
    ((Πₕ i, X i).view p hp).eval i = (X i).view (p.eval i) ((Descends.eval X i).num hp) := by
  simp only [eval,Hom.eval]
  simp

end


@[ext] theorem pi_ext [s.q.Small I] {x y : (Πₕ i, X i).El s}
    (h : ∀ i, x.eval i = y.eval i) : x = y := by
  induction x using El.ind with | view p hp =>
  induction y using El.ind with | view r hr =>
  rw [view_eq]
  by_cases hX : Legal X
  · rw [pi_den, Zone.mem_pi]
    simpa using h
  · rw [← pi_num_not hX]
    exact Zone.sub_mem _ hp hr


open Classical in
def pi [s.q.Small I] (x : ∀ i, (X i).El s) : (Πₕ i, X i).El s :=
  if h : ∃ y : (Πₕ i, X i).El s, ∀ i, y.eval i = x i then h.choose else 0

variable [s.q.Small I]
theorem pi_eq {x : ∀ i, (X i).El s} {y : (Πₕ i, X i).El s}
    (h : ∀ i, y.eval i = x i) : pi x = y := by
  have e : ∃ y : (Πₕ i, X i).El s, ∀ i, y.eval i = x i := ⟨y,h⟩
  rw [pi, dite_eq_left e]
  exact pi_ext fun i => (e.choose_spec i).trans (h i).symm

@[simp] theorem pi_eta (x : (Πₕ i, X i).El s) : pi (fun i => x.eval i) = x :=
  pi_eq fun _ => rfl

@[simp] theorem pi_zero : pi (fun i => (0 : (X i).El s)) = 0 := pi_eq fun i => eval_zero i


theorem pi_mem_num {p : ∀ i, C.Pin s (X i).wire}
    (k : ∀ i, p i ∈ₕ (X i).num)
    (hX : Legal X := by legal) (hp : Legal p := by legal) :
    Pin.pi p ∈ₕ (Πₕ i, X i).num := by
  rw [pi_num, Zone.mem_pi]
  simpa (disch := licit) using k

theorem pi_view (p : ∀ i, C.Pin s (X i).wire) (k : ∀ i, p i ∈ₕ (X i).num)
    (hX : Legal X := by legal) (hp : Legal p := by legal) :
    pi (fun i => (X i).view (p i) (k i)) = (Πₕ i, X i).view (Pin.pi p) (pi_mem_num k hX hp) := by
  apply pi_eq
  simp (disch := licit)

@[simp] theorem eval_pi {x : ∀ i, (X i).El s} {i : I}
    (hX : Legal X := by legal) (hx : Legal x := by legal) :
    (pi x).eval i = x i := by
  obtain ⟨p,hp,k,rfl⟩ := lift_view hx
  rw [pi_view p k]
  simp (disch := licit)


end Obj.El

namespace Obj

theorem lift_view₂ {T : Probe} {J : T → NSA.Obj.{0}} {Y : ∀ t, J t → C.Obj}
    [∀ i, Testable (J i)] {x : ∀ t i, (Y t i).El s}
    (hx : Legal x) (hJ : Legal J) :
    ∃ p : ∀ t i, C.Pin s (Y t i).wire, Legal p ∧
    ∃ k : ∀ t i, p t i ∈ₕ (Y t i).num,
      x = fun t i => (Y t i).view (p t i) (k t i) := by
  have sel : ∃ p : ∀ t i, C.Pin s (Y t i).wire, Legal p ∧
      ∀ t i, ∃ k, x t i = (Y t i).view (p t i) k := by
    apply select2 hJ (fun t i p => ∃ k, x t i = (Y t i).view p k)
    intro K _ t ht i hi
    obtain ⟨p,hp,k,H⟩ := lift_view (x := fun j => x (t j) (i j)) (by legal)
    exact ⟨p,hp,fun j => ⟨k j,congrFun H j⟩⟩
  obtain ⟨p,hp,k⟩ := sel
  exact ⟨p,hp,fun t i => (k t i).choose,funext fun t => funext fun i => (k t i).choose_spec⟩

@[legal] theorem El.legal_pi : Legal (@El.pi G kx C s) := by
  legal_intro T J hJ m hm Y hY n hn x hx
  obtain ⟨p,hp,k,rfl⟩ := lift_view₂ hx.asLegal hJ.asLegal
  have hpp := plot_iff_legal.mpr hp
  simp only [El.pi_view (hX := hY.legal _) (hp := hpp.legal _)]
  legal


namespace El
variable [s.q.Small I]

theorem exists_pi {p : (Πₕ i, X i).El s → Prop} (hX : Legal X := by legal) :
    (∃ x, p x) ↔ ∃ a, Legal a ∧ p (pi a) :=
  ⟨fun ⟨x,h⟩ => ⟨x.eval, by legal, by simpa⟩,
    fun ⟨_,_,h⟩ => ⟨_,h⟩⟩

theorem forall_pi {p : (Πₕ i, X i).El s → Prop} (hX : Legal X := by legal) :
    (∀ x, p x) ↔ ∀ a, Legal a → p (pi a) :=
  ⟨fun h _ _ => h _, fun h x => by simpa using h x.eval (by legal)⟩

end El
end Obj

end OAI.NumberTheory.RankCircuits.HX
