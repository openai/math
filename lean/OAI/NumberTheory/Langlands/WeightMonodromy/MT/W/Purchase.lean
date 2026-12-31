module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Certificate
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Extend

/-!
# Buying the certificate

Assign shifts to rows and columns to make each input score
positive after paying the shift; output shift is sum of shifts.
The certificate-product theorem follows at raw, tape and window level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter Topology

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] {H : Hub B p}
  {A D : Node p} {k l : ℕ} {R : ℝ} {f g : Image}

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
open scoped Classical

structure Book (p : ℕ) (r : I → Image) where
  k : I → ℕ
  free : ∃ i, k i = 0
  beam (i) : Beam (r i - rate (fee p (k i)))

namespace Book
variable {r : I → Image} (b : Book p r)

def row (i : I) : Row := ⟨b.k i,_,b.beam i⟩

def sheet : Sheetlet :=
  ⟨Finset.univ.image b.row, let ⟨i,e⟩ := b.free; ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i),e⟩⟩

omit [Fact p.Prime] in
lemma profile : peak p b.sheet = canopy r := by
  apply canopy_mk
  intro x y
  simp [le_peak,sheet,row,Row.quotation]

def item (t : ℝ) (i) := (b.row i).heat t

omit [Fact p.Prime] [Nonempty I] in
lemma mem (t : ℝ) (a) :
    a ∈ (b.sheet.heat t).rows ↔ ∃ i, b.item t i = a := by
  simp [Sheetlet.heat, Sheetlet.map, sheet, Finset.image_image,item]

end Book

namespace Plan
variable (C : Plan I J)

omit [Nonempty I] [Nonempty J] in
private lemma choose_fees (p : ℕ) [Fact p.Prime] (w : I → J → ℝ)
    (h : ∃ i, ∀ j, 0 < w i j) :
    ∃ k : I → ℕ, (∃ i, k i = 0) ∧ ∀ i j, 0 < w i j + fee p (k i) := by
  obtain ⟨i,h⟩ := h
  have e : ∀ᶠ n in atTop, ∀ i j, 0 < w i j + fee p n :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((fee_tends p).eventually (eventually_gt_atTop (-w i j))).mono fun _ v => by linarith
  obtain ⟨n,e⟩ := e.exists
  refine ⟨fun j => if j = i then 0 else n,⟨i,ite_eq_left rfl⟩,fun j k => ?_⟩
  by_cases z : j = i
  · simpa [z,fee] using h k
  simpa [z] using e j k

structure Pricing (p : ℕ) where
  k : I → ℕ
  d : J → ℕ
  free : ∃ i, k i = 0
  gratis : ∃ j, d j = 0
  posL (i j) : 0 < (C.cell i j).a + fee p (k i)
  posR (i j) : 0 < (C.cell i j).b + fee p (d j)

omit [Nonempty I] [Nonempty J] in
lemma purchase : Nonempty (C.Pricing p) :=
  let ⟨_,a,t⟩ := choose_fees p _ C.left
  let ⟨_,b,v⟩ := choose_fees p _ C.right
  ⟨⟨_,_,a,b,t,fun _ _ => v _ _⟩⟩

namespace Pricing
variable {C} (P : C.Pricing p)

def left : Book p C.row where
  k := P.k
  free := P.free
  beam i := by
    rw [row,← bouquet_sub]
    apply bouquet_beam
    intro j
    rw [Stamp.L,sharp_sub]
    exact .sharp (Stamp.pilot _) (P.posL i j)

def right : Book p C.col where
  k := P.d
  free := P.gratis
  beam j := by
    rw [col,← bouquet_sub]
    apply bouquet_beam
    intro i
    rw [Stamp.R,sharp_sub]
    exact .sharp (Stamp.pilot _) (P.posR i j)

abbrev a (i j) := (C.cell i j).a + fee p (P.k i)
abbrev b (i j) := (C.cell i j).b + fee p (P.d j)

omit [Fact p.Prime] [Nonempty I] [Nonempty J] [Fintype I] [Fintype J] in
lemma dot_fee (i j) :
    C.dot (i,j) - rate (fee p (P.k i + P.d j)) =
      sharp (C.cell i j).slope (P.a i j + P.b i j) := by
  rw [dot,Stamp.O,sharp_sub]
  congr 1
  simp only [a,b,fee,Nat.cast_add]
  ring

def out : Book p C.dot where
  k e := P.k e.1 + P.d e.2
  free := let ⟨i,t⟩ := P.free; let ⟨j,v⟩ := P.gratis; ⟨⟨i,j⟩,by simp [t,v]⟩
  beam := by
    rintro ⟨i,j⟩
    rw [P.dot_fee]
    exact .sharp (Stamp.pilot _) (add_pos (P.posL i j) (P.posR i j))

end Pricing
end Plan

def Cross {B : Bank} {S : Type} [CommRing S] [Finite S] (x y z : Probe B S) : Prop :=
  ∀ (m : Model B) {a b}, m.Read x a → m.Read y b → m.Read z (a*b)

namespace Plan.Pricing
variable {C : Plan I J} (P : C.Pricing p) (H : Hub B p)

lemma entry (l) (hr : 0 < R) (t i j) :
    ∀ᶠ A in big p,
      Cross (H.query A l R (P.left.item t i).f) (H.query A l R (P.right.item t j).f)
        (H.query A l R (P.out.item t (i,j)).f) := by
  have v := (C.cell i j).pilot.add (.const t)
  filter_upwards [H.product l hr v (P.posL i j) (P.posR i j),
    H.ev_valid hr (P.left.item t i).beam,H.ev_valid hr (P.right.item t j).beam,
    H.ev_valid hr (.sharp v (P.posL i j)),H.ev_valid hr (.sharp v (P.posR i j))]
    with D mlt vf vg va vb m x y hx hy
  have e : (P.out.item t (i,j)).f = _ := congrArg (· + flat t) (P.dot_fee i j)
  rw [e,sharp_add]
  refine mlt m _ _ (hx.mono (va.mono vf ?_)) (hy.mono (vb.mono vg ?_))
  all_goals
    apply film_le
    rw [← sharp_add,← sharp_sub]
  · exact .of_forall fun x => add_le_add (sub_le_sub (bouquet_ge (fun j => (C.cell i j).L)
      j x) le_rfl) le_rfl
  · exact .of_forall fun x => add_le_add (sub_le_sub (bouquet_ge (fun i => (C.cell i j).R)
      i x) le_rfl) le_rfl

lemma strip (l) (hr : 0 < R) (t) :
    ∀ᶠ A in big p,
      Cross (H.strip l R P.left.sheet t A) (H.strip l R P.right.sheet t A)
        (H.strip l R P.out.sheet t A) := by
  filter_upwards [H.ev_uses hr (P.left.sheet.heat t),H.ev_uses hr (P.right.sheet.heat t),
    H.ev_uses hr (P.out.sheet.heat t),
    eventually_all.mpr (fun i => eventually_all.mpr (P.entry H l hr t i))]
    with D u v w k _ _ _ hx hy
  refine looser (fun _ _ => True) (· * ·) ?_ hx hy (fun _ => trivial)
  intro m x y hx hy _
  change m.Read _ (x*y)
  let Q := H.raw D l R (P.out.sheet.heat t)
  refine u.reason hx (fun x => m.Read Q (x*y)) ?_ ?_
  · intro r e x' a
    obtain ⟨i,rfl⟩ := (P.left.mem ..).mp e
    refine v.reason hy (fun y => m.Read Q ((fun z => biller D l (P.k i) (x' z))*y)) ?_ ?_
    · intro r e y' b
      obtain ⟨j,rfl⟩ := (P.right.mem ..).mp e
      have c := w.speak ((P.out.mem ..).mpr ⟨(i,j),rfl⟩) (k i j m a b)
      refine (congrArg (m.Read Q) (funext fun z => ?_)).mp c
      change Stack.teich p l ((p:D.s) ^ (P.k i + P.d j)) * (x' z * y' z) =
        Stack.teich p l ((p:D.s) ^ P.k i) * x' z * (Stack.teich p l ((p:D.s) ^ P.d j) * y' z)
      rw [pow_add,map_mul,mul_mul_mul_comm]
    · intros _ _ a b; rw [mul_add]; exact a.add b
  · intros _ _ a b; rw [add_mul]; exact a.add b

end Plan.Pricing

lemma floor_post₂ {X Y : AL} {m : Model B} {x : Ω → X} {y : Ω → Y}
    (hx : m.Read (A := X) floorQ x) (hy : m.Read (A := Y) floorQ y)
    (Z : AL) (w : X → Y → Z) :
    m.Read (A := Z) floorQ (fun i => w (x i) (y i)) := by
  have a := Model.read_pair.mpr ⟨hx,hy⟩
  rw [floorQ,floorQ,Em.pair_c] at a
  exact a.anchor_post Z (Function.uncurry w)

namespace Hub
variable (H) (C : Plan I J)

lemma tape_buy (l) (hr : 0 < R) :
    ∀ᶠ A in big p, Cross (H.tape l R C.f A) (H.tape l R C.g A) (H.tape l R C.h A) := by
  obtain ⟨P⟩ := C.purchase (p := p)
  obtain ⟨t,a,b,c⟩ := (((H.good l hr C.tent_f).plays _ P.left.profile).and
    (((H.good l hr C.tent_g).plays _ P.right.profile).and
      ((H.good l hr C.tent_h).plays _ P.out.profile))).exists
  filter_upwards [a,b,c,P.strip H l hr t] with _ i j k z
  rwa [i,j,k]

lemma buy [EmMetricTheorem] (hf : Cap A l C.f) (hg : Cap A l C.g) (hh : Cap A l C.h) :
    Cross (H.display A l C.f) (H.display A l C.g) (H.display A l C.h) := by
  have f := ProperTent.mk C.tent_f hf
  have g := ProperTent.mk C.tent_g hg
  have h := ProperTent.mk C.tent_h hh
  rw [H.display_tent f,H.display_tent g,H.display_tent h]
  obtain ⟨_,r,a,b,c⟩ := ((eventually_gt_atTop 0).and ((H.hears f).and
    ((H.hears g).and (H.hears h)))).exists
  obtain ⟨_,e,i,j,k,t⟩ := ((ev_edge A).and (a.rises.and (b.rises.and
    (c.falls.and (H.tape_buy C l r))))).exists
  intro m x y hx hy
  have sx := hx.mono a.sheet.floor
  have sy := hy.mono b.sheet.floor
  obtain ⟨_,u,p⟩ := Safe.lift sx e
  obtain ⟨_,v,q⟩ := Safe.lift sy e
  exact k e m (floor_post₂ sx sy (pile _ _ A.s) (· * ·))
    (t m (i e m hx u p) (j e m hy v q)) (fun _ => (p _).mul (q _))

end Hub
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
