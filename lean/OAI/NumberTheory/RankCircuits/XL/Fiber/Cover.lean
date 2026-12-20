module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Octave

/-!
# Cartier page representatives

We set up the following conditions on a representative on a page.

* `Round`: just the horizontal condition (divisor divisible on
  generic fiber).
* `Mild`: value classes correct at all cuts, horizontal or vertical.
* `Cover`: Kummer-Cartier at all points. Mild is necessary; also
  sufficient on minimal pages. In general under mildness it's enough
  to check Cartier at knots.
* `Bark`: also normalized to be a vertical unit.

Cover is what we need to define the subgroup of classes which are
Cartier on some page. We also prepare applications of our abstract
algebraization results (`Fabric`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {p q : Primes}

variable {n d : ℕ} {w : V p} {f : X}

variable {g : X}

namespace Page

/-- Just horizontal. -/
def Round (A : Page q) (n : ℕ) (f : X) : Prop := Horiz (fiber A.M A.K) n f

/-- Divisor divisible at all cuts. -/
def Mild (A : Page q) (n : ℕ) (f : X) : Prop := CutRoot (sky q) A.F n f

/-- Kummer-Cartier. -/
structure Cover (A : Page q) (n : ℕ) (f : X) : Prop where
  ne : f ≠ 0
  mem : f ∈ A.F
  local_root (x : A.Point) : Cartier A.F x.R n f

/-- Normalized. -/
structure Bark (A : Page q) (n : ℕ) (f : X) : Prop where
  nice : A.Cover n f
  shine : Shine q f

variable {A B : Page q}

lemma Round.memF (h : A.Round n f) : f ∈ A.F := A.mem_F.mpr h.mem

lemma Round.horiz (h : A.Round n f) : Horiz (full A.M) n f :=
  h.mono inf_le_left

lemma Round.wave (h : A.Round n f) (o : Octave p n) :
    ∃ w : V p, Rep n w f := by
  obtain ⟨_,rfl⟩ := o
  exact Horiz.exists_rep _ h.horiz (NeZero.pos _)

lemma Round.at_level (h : A.Round n f) (o : Octave p n) (r : Rep n w f) :
    At A.M w := by
  obtain ⟨_,rfl⟩ := o
  exact ⟨_,_,r,h.horiz⟩

lemma Round.to_mild (h : A.Round n f) (vert : ∀ s : Sail q, ∃ x ∈ A.F, s.w (f * x^n) = 1) :
    A.Mild n f := by
  refine ⟨h.ne,h.memF,?_⟩
  rintro _ (⟨r,rfl⟩|⟨s,rfl⟩)
  · obtain ⟨_,a,b⟩ := h.unit r.w r.place
    exact ⟨_,A.safe.inv (A.mem_F.mpr a),by rwa [inv_pow,← div_eq_mul_inv]⟩
  exact vert s

namespace Mild

lemma round (h : A.Mild n f) : A.Round n f :=
  ⟨A.mem_F.mp h.mem,h.ne,fun v hv =>
    let ⟨_,a,b⟩ := h.root v (Seat.cut ⟨v,hv⟩)
    ⟨_,A.mem_F.mp (A.safe.inv a),by rwa [inv_pow,div_inv_eq_mul]⟩⟩

lemma one : A.Mild n 1 :=
  ⟨one_ne_zero,A.safe.box.one_mem,fun _ _ => ⟨_,A.safe.box.one_mem,by simp⟩⟩

lemma mul (h : A.Mild n f) (k : A.Mild n g) : A.Mild n (f*g) := by
  refine ⟨mul_ne_zero h.ne k.ne,A.safe.box.mul_mem h.mem k.mem,fun v hv => ?_⟩
  obtain ⟨_,a,x⟩ := h.root v hv
  obtain ⟨_,b,y⟩ := k.root v hv
  exact ⟨_,A.safe.box.mul_mem a b,by rw [mul_pow,mul_mul_mul_comm,map_mul,x,y,one_mul]⟩

lemma inv (h : A.Mild n f) : A.Mild n f⁻¹ := by
  refine ⟨inv_ne_zero h.ne,A.safe.inv h.mem,fun v hv => ?_⟩
  obtain ⟨_,a,x⟩ := h.root v hv
  exact ⟨_,A.safe.inv a,by rw [inv_pow,← mul_inv,map_inv₀,x,inv_one]⟩

lemma div (h : A.Mild n f) (k : A.Mild n g) : A.Mild n (f/g) := by
  rw [div_eq_mul_inv]
  exact h.mul k.inv

lemma up (h : A.Mild n f) (l : A ≤ B) : B.Mild n f :=
  ⟨h.ne, mono l h.mem,fun v hv =>
    let ⟨_,a,b⟩ := h.root v hv
    ⟨_,mono l a,b⟩⟩

lemma cut (h : A.Mild n f) (x : A.Point) : CutRoot (beams q x.R) A.F n f :=
  ⟨h.ne,h.mem,fun _ hv => h.root _ hv.1⟩

variable [FiberAPI]

lemma smul (h : A.Mild n f) {a} (g : a ∈ harbor q) (s : Sends a A.F B.F) :
    B.Mild n (a • f) := by
  refine ⟨puff_ne _ h.ne,s h.mem,fun v hv => ?_⟩
  obtain ⟨_,a,b⟩ := h.root _ (sky_slide hv (inv_mem g))
  rw [slide_inv,smul_mul',smul_pow'] at b
  exact ⟨_,s a,b⟩

variable [MicAPI X]

lemma minimal (h : A.Mild n f) (m : A.Minimal) (pos : 0 < n) : A.Cover n f :=
  ⟨h.ne,h.mem,fun x =>
    let ⟨_,_,e⟩ := x.regular m
    MicAPI.regular x.sheet e pos (h.cut x)⟩

lemma cover (h : A.Mild n f) (pos : 0 < n)
    (knots : ∀ x : A.Point, x.Knot → Cartier A.F x.R n f) : A.Cover n f := by
  refine ⟨h.ne,h.mem,fun x => ?_⟩
  by_cases k : x.Knot
  · exact knots x k
  obtain ⟨_,e⟩ := (Point.trim k).gen
  exact MicAPI.regular x.sheet e pos (h.cut x)

end Mild

variable [FiberAPI]

lemma round (fF : f ∈ A.F) (h : Horiz (full A.M) n f) : A.Round n f :=
  h.to_fiber A.large A.roots (A.mem_F.mp fF).2

lemma Point.Knot.over {x : A.Point} (k : x.Knot) : x.seat.OverKnot :=
  ⟨_,x.lands.symm ▸ k⟩

lemma hit (A : Page q) {v} (hv : v ∈ sky q) : ∃ x : A.Point, v ∈ beams q x.R := by
  rcases hv with ⟨r,rfl⟩|⟨s,rfl⟩
  · exact ⟨_, (Point.seat_beam _).mpr rfl⟩
  obtain ⟨_,k⟩ := (first q 1).knot_exists one_ne_zero
  exact ⟨_,(k.over.all A).2 s⟩

namespace Cover

lemma mild (h : A.Cover n f) : A.Mild n f := by
  refine ⟨h.ne,h.mem,fun v hv => ?_⟩
  obtain ⟨x,w⟩ := A.hit hv
  obtain ⟨_,a,b⟩ := h.local_root x
  exact ⟨_,a,(x.cuts.unit_iff.mp b).2.2 v w⟩

lemma up (h : A.Cover n f) (l : A ≤ B) : B.Cover n f := by
  refine ⟨h.ne,mono l h.mem,fun x => ?_⟩
  obtain ⟨_,a,b⟩ := h.local_root (A.land x.seat)
  exact ⟨_,mono l a,by silk [x.lands ▸ mono_land l x.seat]⟩

lemma smul [MicAPI X] (h : A.Cover n f) {a} (g : a ∈ harbor q) (s : Sends a A.F B.F)
    (pos : 0 < n) : B.Cover n (a • f) := by
  refine (h.mild.smul g s).cover pos fun x k => ?_
  obtain ⟨_,b,u⟩ := h.local_root (A.land (x.seat.push a⁻¹))
  have t := (k.clear.sends g s x.lands).unit u
  rw [smul_mul',smul_pow'] at t
  exact ⟨_,s b,t⟩

omit [FiberAPI]

lemma nth (hf : f ∈ A.F) (nf : f ≠ 0) : A.Cover n (f^n) :=
  ⟨pow_ne_zero _ nf, A.safe.box.pow_mem hf _, fun x =>
    ⟨_,A.safe.inv hf,by rw [← mul_pow,mul_inv_cancel₀ nf,one_pow]; silk [x.ring]⟩⟩

lemma one : A.Cover n 1 :=
  one_pow (M := X) n ▸ nth A.safe.box.one_mem one_ne_zero

lemma mul (h : A.Cover n f) (k : A.Cover n g) : A.Cover n (f*g) := by
  refine ⟨mul_ne_zero h.ne k.ne,A.safe.box.mul_mem h.mem k.mem,fun x => ?_⟩
  obtain ⟨_,a,y⟩ := h.local_root x
  obtain ⟨_,b,z⟩ := k.local_root x
  exact ⟨_,A.safe.box.mul_mem a b,by rw [mul_pow,mul_mul_mul_comm]; silk [x.ring]⟩

lemma inv (h : A.Cover n f) : A.Cover n f⁻¹ :=
  ⟨inv_ne_zero h.ne,A.safe.inv h.mem,fun x =>
    let ⟨_,a,y⟩ := h.local_root x
    ⟨_,A.safe.inv a,by rw [inv_pow,← mul_inv]; silk [y]⟩⟩

lemma raise (h : A.Cover n f) (d : ℕ) : A.Cover (n*d) (f^d) :=
  ⟨pow_ne_zero _ h.ne,A.safe.box.pow_mem h.mem _,fun x =>
    let ⟨_,a,y⟩ := h.local_root x
    ⟨_,a,by rw [pow_mul,← mul_pow]; silk [y,x.ring]⟩⟩

end Cover

lemma Mild.normalize (h : A.Mild n f) (pos : 0 < n) :
    ∃ y ∈ A.F, y ≠ 0 ∧ Shine q (f * y^n) := by
  choose g b e using fun i : A.Panel => h.root _ i.sail.cut
  obtain ⟨y,a,k⟩ := A.approximate g b (fun i => i.sail.w (g i)) (fun i => by mist only [pos,e i])
  have fF : f*y^n ∈ A.F := by silk [h.mem,A.safe]
  have z : Shine q (f*y^n) := by
    intro s
    rw [(A.same ..).mp (A.panel s).back.symm fF]
    have k := k (A.panel s).sail
    rw [Panel.back] at k
    have t : (A.panel s).sail.w y = (A.panel s).sail.w (g (A.panel s)) := by mist only [k]
    simpa only [map_mul,map_pow,t] using e (A.panel s)
  exact ⟨_,a,by mist only [pos,z (mast q)],z⟩

lemma Cover.normalize (h : A.Cover n f) (pos : 0 < n) :
    ∃ y ∈ A.F, y ≠ 0 ∧ A.Bark n (f * y^n) :=
  let ⟨_,a,b,z⟩ := h.mild.normalize pos
  ⟨_,a,b,h.mul (Cover.nth a b),z⟩

namespace Bark

lemma up (h : A.Bark n f) (l : A ≤ B) : B.Bark n f :=
  ⟨h.nice.up l,h.shine⟩

lemma vu (h : A.Bark n f) (i : A.Panel) : UnitAt i.W f :=
  i.tick.unit.mpr ⟨h.nice.mem,h.shine i.sail⟩

lemma fabric (h : A.Bark n f) : A.fabric.Bark n f :=
  ⟨h.vu,h.nice.local_root⟩

lemma make (h : A.fabric.Bark n f) : A.Bark n f :=
  let z s := (A.tick s).unit.mp (h.vu (A.panel s))
  ⟨⟨(h.vu (A.panel (mast q))).ne, (z (mast q)).1, h.cartier⟩, fun s => (z s).2⟩

end Bark

lemma Point.split (x : A.Point) (hf : f ∈ x.R) (pos : 0 < n) :
    ∃ b ∈ x.R, f - b^n ∈ x.m := by
  obtain ⟨c,a,s,k⟩ := x.residue hf
  obtain ⟨d,p⟩ := IsAlgClosed.exists_pow_nat_eq (rem q c) pos
  obtain ⟨b,u,t,rfl⟩ := rem_surj q d
  refine ⟨_,x.fine.snowO u t,?_⟩
  rw [← sub_add_sub_cancel f (constX c),← map_pow, ← map_sub]
  refine add_mem k ((x.const_small (A.snow_le (sub_mem a (pow_mem u _)))).mpr ?_)
  exact (rem_eq_iff q s (by mist only [t])).mp (by rw [rem_pow,p])

lemma tamed (A : Page q) (c : Cool q n) : A.fabric.Tame n :=
  ⟨c.pos, fun x => x.fine.nat_unit c, fun i => i.fine.nat_unit c,
    fun x _ h => x.split h.mem c.pos⟩

lemma Cover.tint (h : A.Cover n f) (pos : 0 < n) (x : A.Point) :
    ∃ y ∈ A.F, Tint x.m f (y^n) := by
  obtain ⟨a,fA,u⟩ := h.local_root x
  obtain ⟨b,s,t⟩ := x.split u.mem pos
  refine ⟨b/a,by silk [x.le,A.safe],Tint.make x.ring ?_⟩
  have v : UnitAt x.R (b^n) := by silk [x.ring]
  rw [div_pow,div_div_eq_mul_div,div_sub_one v.ne]
  silk [x.ring]

end Page

variable [FiberAPI]

/-- Cartier space, for C in Glacier. -/
def cart (p q : Primes) : AddSubgroup (V p) where
  carrier := {w | ∃ n, Octave p n ∧ ∃ f, Rep n w f ∧ ∃ A : Page q, A.Cover n f}
  zero_mem' := ⟨_,.one,_,.one,Page.first q 0,.one⟩
  neg_mem' := by
    rintro _ ⟨_,o,_,r,_,h⟩
    exact ⟨_,o,_,r.neg,_,h.inv⟩
  add_mem' := by
    rintro _ _ ⟨n,o,_,r,A,h⟩ ⟨d,e,_,s,B,k⟩
    obtain ⟨_,a,b⟩ := exists_ge_ge A B
    have t := s.raise n
    have k := (k.up b).raise n
    rw [mul_comm] at t k
    exact ⟨_,o.mul e,_,(r.raise d).add t,_,((h.up a).raise d).mul k⟩

lemma Page.Cover.cartier {A : Page q} (h : A.Cover n f) (o : Octave p n) (r : Rep n w f) :
    w ∈ cart p q :=
  ⟨_,o,_,r,_,h⟩

namespace Cart

lemma bark (h : w ∈ cart p q) :
    ∃ n, Octave p n ∧ ∃ f, Rep n w f ∧ ∃ A : Page q, A.Bark n f :=
  let ⟨_,o,_,r,_,k⟩ := h
  let ⟨_,_,a,b⟩ := k.normalize o.pos
  ⟨_,o,_,r.shift a,_,b⟩

lemma hush (h : w ∈ cart p q) (r : Seat q) :
    w ∈ hushAt p r.dust :=
  let ⟨_,o,_,rep,A,k⟩ := h
  let ⟨_,_,t⟩ := k.tint o.pos (A.land r)
  hush_at o rep (t.mono (r.dust_le A))

lemma move [MicAPI X] (h : w ∈ cart p q) {a} (g : a ∈ harbor q) :
    cxCV a • w ∈ cart p q :=
  let ⟨_,o,_,rep,A,k⟩ := h
  let ⟨_,s⟩ := (A.raise g).exists
  (k.smul g s o.pos).cartier o (rep.smul _)

lemma anchored [MicAPI X] (p q) : Glacier.Anchored q (cart p q) := by
  rintro a ⟨τ,b⟩ _ h
  rw [← gust_cv a τ b]
  exact move h (gust_mem ..)

end Cart
end OAI.NumberTheory.RankCircuits.XL.Fiber
