module

public import OAI.NumberTheory.RankCircuits.Torque.Spar.Splice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Pas.Bit


variable {S A : NSA.Obj.{0}}

@[internal] def join (b : Bit S) (f g : S ⟶ᵢ A) : S ⟶ᵢ A :=
  ★(fun i => if b.get i then g i else f i)

variable {b : Bit S} {f g : S ⟶ᵢ A}

lemma join_cases (b : Bit S) (f g : S ⟶ᵢ A) (i : S) :
    (b i = std false ∧ b.join f g i = f i) ∨
      (b i = std true ∧ b.join f g i = g i) := by
  standardize; cases h : b.get i <;> simp [h]

lemma take_left (h : hpFree b f) (g : S ⟶ᵢ A) : b.take false (b.join f g) = f := by
  standardize with h; funext; simp [h _ _]

lemma take_right (f : S ⟶ᵢ A) (h : hpFree b g) : b.take true (b.join f g) = g := by
  standardize with h; funext; simp [h _ _]

lemma free_join {A' : NSA.Obj.{0}} {p : HP S A'} (o : hpOrth p b)
    (h : hpFree p f) (j : hpFree p g) : hpFree p (b.join f g) := by
  standardize with o h j
  intro i a; simp [o.free _ _,h _ _,j _ _]

end Pas.Bit

namespace Ink

/-- Scalar parameters in a rotor of a given size. -/
structure Blade (s : Slot) (m : ℕˢ) where
  ready : Ready s
  dyad : TwoSize m
  teeth : comb ∣ m
  vol : Vol m

  w : ℝˢ
  θ : ℝˢ
  one : 1 ≤ w
  capacity : hexp w ≼ₐ[pasFuel] 1
  slim : θ ≺ 1
  pos : 0 < θ
  inv : θ⁻¹ ≤ Q 100000
  slope : s.t * pencilWidth ≤ θ * m * θ
  wide : pencilWidth * s.a / hsqrt (hsqrt packetLog) ≺ m * θ
  light : m / pencilWidth * w ≺ s.a * hsqrt packetLog

structure Fan (z : Archive) (s : Slot) (m : ℕˢ) extends Blade s m where
  b : Bit z.Spect
  y : HP z.Spect (HFin m)
  orth : hpOrth b y
  h : Steps z
  fb : hpFree b h
  fy : hpFree y h
  space (i) : (m : ℝˢ) ≤ |(h i : ℝˢ)| ∧ |(h i : ℝˢ)| ≤ m * hexp w
  l : ℤˢ
  d : ℤˢ

namespace Fan
variable {z : Archive} {s : Slot} {m : ℕˢ}
variable (f : Fan z s m)

abbrev span := hpPair f.b f.y f.orth
abbrev right := iconst _ f.l + f.d • hpNode f.y
abbrev left := f.right + f.d • f.h
abbrev line := f.b.join f.left f.right

lemma span_free : hpFree f.span (-f.h) := by
  have b := f.fb
  have y := f.fy
  apply hpFree.neg
  standardize with b y; exact b.pair y _

def rotor : Rotor z.Spect m :=
  ★[span := f.span, g := -f.h, j := f.span_free, k := f.line, t := f.θ, w := f.w](
    ⟨⟨span,g,j⟩,k,t,t,w⟩)


lemma rotor_bit : f.rotor.plug = f.b := by
  unfold rotor span; standardize
  apply Port.pair_sub_fst; assumption

lemma rotor_page : f.rotor.page = f.y := by
  unfold rotor span; standardize
  apply Port.pair_sub_snd; assumption

lemma rotor_strip : f.rotor.strip = f.span := by unfold rotor; standardize; rfl
lemma rotor_k : f.rotor.k = f.line := by unfold rotor; standardize; rfl
lemma rotor_a : f.rotor.a = f.θ := by unfold rotor; standardize; rfl
lemma rotor_θ : f.rotor.θ = f.θ := by unfold rotor; standardize; rfl
lemma rotor_w : f.rotor.w = f.w := by unfold rotor; standardize; rfl
lemma rotor_gap : f.rotor.gap = -f.h := by unfold rotor; standardize; rfl


private lemma rail_affine {S : Type} {m : ℕ}
    (b : Port S Bool) (y : Port S (Fin m)) (o : b.Orth y)
    (h : S → ℤ) (e : (b.pair y o).Free (-h))
    (fb : b.Free h) (fy : y.Free h) (l d : ℤ) :
    let r : Rail S m := ⟨b.pair y o,-h,e⟩
    let right := (fun _ => l) + d • fun i => ((y.get i : ℕ) : ℤ)
    r.Affine (fun i => if b.get i then right i else (right + d • h) i) := by
  intro r right i
  refine ⟨d,l+d*h i,?_⟩
  rintro ⟨(_|_),j⟩ <;> rw [Rail.node_put] <;>
    simp [right,r,Port.pair_put,o.free _ _,fb _ _,fy _ _] <;> ring

lemma affine : ★[D := f.rotor](D.rail.Affine D.k) := by
  have b := f.fb
  have y := f.fy
  unfold rotor
  standardize with b y
  apply rail_affine <;> assumption


lemma right_free : hpFree f.b f.right := by
  apply hpFree.add
  · standardize; intro; intros; rfl
  · exact f.orth.node.smul _

lemma left_free : hpFree f.b f.left := f.right_free.add (f.fb.smul _)

lemma left_eq : f.rotor.tail false = f.left := by
  rw [Rotor.tail,f.rotor_bit,f.rotor_k]
  exact Bit.take_left f.left_free _

lemma right_eq : f.rotor.tail true = f.right := by
  rw [Rotor.tail,f.rotor_bit,f.rotor_k]
  exact Bit.take_right _ f.right_free

lemma valid : f.rotor.Valid s.t := by
  rw [Rotor.Valid,f.rotor_θ,f.rotor_a,f.rotor_w,f.rotor_gap]
  have t : f.θ ≤ 1 := by xtrop only [f.slim]
  refine ⟨⟨f.pos,t,f.inv⟩,⟨f.pos,t⟩,f.slope,⟨f.one,fun i => ?_⟩,?_⟩
  · rw [Arr.neg_apply]; push_cast; rw [abs_neg]
    exact f.space _
  · have d := f.teeth
    have p := f.dyad.pos
    have a := f.affine
    standardize with d p a
    exact ⟨⟨p,d⟩,a⟩

lemma bill : f.rotor.bill = m / pencilWidth * f.w := by rw [Rotor.bill,f.rotor_w]

lemma fly (a : LoadsRaw f.line) : Fly z s f.rotor where
  ready := f.ready
  valid := f.valid
  size := ⟨f.vol, by rw [f.rotor_w]; exact f.capacity, by rw [f.rotor_k]; exact a⟩
  wide := by rw [f.rotor_θ]; exact f.wide
  light := by rw [f.bill]; exact f.light
  step := by rw [f.rotor_a]; exact f.slim
  slim := by rw [f.rotor_θ]; exact f.slim
