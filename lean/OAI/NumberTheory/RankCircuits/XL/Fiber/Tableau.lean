module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Octave

/-!
# Graph rectangles

Our graph has sail vertices and knot vertices (given by seats over
knots), all incident. When a class reads trivially on vertices we
compute the obstruction to reading its roots consistently on the
graph. In detail: choose two knot vertices and fix root choices there;
at every sail the two choices differ by a root of unity, computed by
passing through the two edges. The result is a color function on sails.
Changing knot roots adjusts it by a constant; the canonical information
is its differences (obstructions along rectangles).

We establish the properties of a Glacier channel for these differences.
Actual detection of classes by such obstructions will be a separate
matter, using algebraization.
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

lemma Sends.add {a : CX} {R S R' S' : Span X} (h : Sends a R R') (k : Sends a S S') :
    Sends a (R+S) (R'+S') := by
  intro x z
  obtain ⟨_,r,_,s,rfl⟩ := Span.mem_add.mp z
  rw [smul_add]
  exact Span.mem_add.mpr ⟨_,h r,_,k s,rfl⟩

variable [FiberAPI]

/-- Color using two knot vertices. -/
def Tableau (r t : Seat q) (w : V p) (c : Sail q → Hue) : Prop :=
  ∃ n, Octave p n ∧ ∃ f, Rep n w f ∧ ∃ a b,
    Tint r.dust f (a^n) ∧ Tint t.dust f (b^n) ∧
    ∀ s, n • c s = 0 ∧ ∃ d,
      Tint s.dust f (d^n) ∧
      Tint (r.dust + s.dust) d a ∧
      Tint (t.dust + s.dust) d (b * dye (c s))

namespace Tableau

variable {r t : Seat q} {c e : Sail q → Hue}

lemma add {z} (h : Tableau r t w c) (k : Tableau r t z e) :
    Tableau r t (w+z) (c+e) := by
  obtain ⟨n,o,_,rep,a,b,x,y,h⟩ := h
  obtain ⟨m,u,_,re,a',b',x',y',k⟩ := k
  have rr := re.raise n
  rw [mul_comm] at rr
  refine ⟨_,o.mul u,_,(rep.raise _).add rr,a*a',b*b',?_,?_,fun s => ?_⟩
  · rw [mul_pow,pow_mul a,pow_mul' a']
    exact (x.pow _).mul (x'.pow _)
  · rw [mul_pow,pow_mul b,pow_mul' b']
    exact (y.pow _).mul (y'.pow _)
  obtain ⟨v,d,g,i,j⟩ := h s
  obtain ⟨v',d',g',i',j'⟩ := k s
  rw [Pi.add_apply]
  refine ⟨?_,d*d',?_,i.mul i',?_⟩
  · rw [nsmul_add,mul_smul,mul_smul,v',smul_comm,v,smul_zero,smul_zero,add_zero]
  · rw [mul_pow,pow_mul d,pow_mul' d']
    exact (g.pow _).mul (g'.pow _)
  rw [dye_add,mul_mul_mul_comm b]
  exact j.mul j'

lemma neg (h : Tableau r t w c) : Tableau r t (-w) (-c) := by
  obtain ⟨_,o,_,rep,a,b,x,y,h⟩ := h
  refine ⟨_,o,_,rep.neg,a⁻¹,b⁻¹,by rw [inv_pow]; exact x.inv,
    by rw [inv_pow]; exact y.inv,fun s => ?_⟩
  obtain ⟨v,d,g,i,j⟩ := h s
  rw [Pi.neg_apply]
  exact ⟨by rw [neg_nsmul,v,neg_zero],d⁻¹,by rw [inv_pow]; exact g.inv,i.inv,
    by rw [dye_neg,← mul_inv]; exact j.inv⟩

lemma move (h : Tableau r t w c) {a} (g : a ∈ harbor q)
    (r' : Sends a r.dust r.dust) (t' : Sends a t.dust t.dust) (m : ℕ)
    (law : ∀ n, Octave p n → ∀ u, n • u = 0 → a • dye u = dye u ^ m) :
    Tableau r t (cxCV a • w) (fun s => m • c (s.push (inv_mem g))) := by
  obtain ⟨_,o,_,rep,b,l,x,y,h⟩ := h
  refine ⟨_,o,_,rep.smul a,a • b,a • l,by rw [← smul_pow']; exact x.move r',
    by rw [← smul_pow']; exact y.move t',fun s => ?_⟩
  obtain ⟨v,d,k,i,j⟩ := h (s.push (inv_mem g))
  have z := (s.push (inv_mem g)).dust_move g
  rw [Sail.push_pull] at z
  exact ⟨by rw [smul_comm,v,smul_zero], a • d, by rw [← smul_pow']; exact k.move z,
    i.move (r'.add z), by
      rw [dye_pow, ← law _ o _ v, ← smul_mul']
      exact j.move (t'.add z)⟩

variable (pq : p ≠ q) (kr : r.OverKnot) (kt : t.OverKnot)
include pq kr kt

lemma exists_color (hr : w ∈ hushAt p r.dust) (ht : w ∈ hushAt p t.dust)
    (hs : ∀ s : Sail q, w ∈ hushAt p s.dust) :
    ∃ c, Tableau r t w c := by
  obtain ⟨n,o,f,rep,a,x⟩ := hr
  obtain ⟨b,y⟩ := t.fine.hushed pq ht o.ne rep
  have cool := o.cool pq
  have h (s : Sail q) : ∃ c, n • c = 0 ∧ ∃ d,
      Tint s.dust f (d^n) ∧
      Tint (r.dust + s.dust) d a ∧
      Tint (t.dust + s.dust) d (b * dye c) := by
    obtain ⟨_,z⟩ := s.fine.hushed pq (hs s) o.ne rep
    obtain ⟨_,_,d,i⟩ := (kr.edge_fine s).align cool (Span.mem_top _) (Span.mem_top _) x z
    obtain ⟨_,v,j⟩ := (kt.edge_fine s).color cool (Span.mem_top _) (Span.mem_top _) y d
    exact ⟨_,v,_,d,i,j⟩
  exact ⟨_,_,o,_,rep,_,_,x,y,fun s => (h s).choose_spec⟩

lemma flat (h : Tableau r t (0 : V p) c) (s l) : c s = c l := by
  obtain ⟨_,o,_,rep,a,b,x,y,h⟩ := h
  obtain ⟨g,rfl⟩ := rep.of_zero
  have cool := o.cool pq
  obtain ⟨u,hu,f⟩ := r.fine.compare cool (Span.mem_top _) (Span.mem_top _) x.symm
  obtain ⟨v,hv,m⟩ := t.fine.compare cool (Span.mem_top _) (Span.mem_top _) y.symm
  have k (s) : u = v + c s := by
    obtain ⟨tors,_,z,i,j⟩ := h s
    obtain ⟨b,hb,e⟩ := s.fine.compare cool (Span.mem_top _) (Span.mem_top _) z.symm
    have : u = b := (kr.edge_fine s).unique cool hu hb
      (((i.trans (f.mono (by silk))).symm.trans (e.mono (by silk))).cancel)
    rw [this]
    apply (kt.edge_fine s).unique cool hb (by rw [nsmul_add,hv,tors,add_zero])
    refine Tint.cancel (a := g) ?_
    rw [dye_add,← mul_assoc]
    exact (e.symm.mono (by silk)).trans
      (j.trans ((m.mono (by silk)).mul (Tint.refl (dye_ne _))))
  exact add_left_cancel ((k s).symm.trans (k l))

lemma difference (h : Tableau r t w c) (k : Tableau r t w e) (s l) :
    c s - c l = e s - e l := by
  have z := h.add k.neg
  rw [add_neg_cancel] at z
  have : c s + -e s = c l + -e l := z.flat pq kr kt s l
  exact sub_eq_sub_iff_sub_eq_sub.mpr (by simpa only [sub_eq_add_neg] using this)

end Tableau

lemma dawn_dye (c : Cool q n) {u : Hue} (h : n • u = 0) :
    dawn q • dye u = dye u ^ q.val := by
  apply (mast q).fine.rigid c
  · have b : glow q (dye u) = 1 := by rw [dye,glow_const]; exact (c.snow h).2
    apply Tint.make (mast q).center_ring
    rw [div_sub_one (pow_ne_zero _ (dye_ne _)),(mast q).mem_dust]
    change glow q _ < 1
    mist only [b,Dawn.power b.le]
  rw [← smul_pow',pow_right_comm,dye_tors h,smul_one,one_pow]

/-- Rectangle read. -/
def stripe (r t : Seat q) (w : V p) (x y : Gq q) : Hue :=
  let c := Classical.epsilon (Tableau r t w)
  c (pennon x) - c (pennon y)

variable {r t : Seat q} {c : Sail q → Hue}
variable (pq : p ≠ q) (kr : r.OverKnot) (kt : t.OverKnot)
include pq kr kt

lemma Tableau.eval (h : Tableau r t w c) (x y) :
    stripe r t w x y = c (pennon x) - c (pennon y) :=
  Tableau.difference pq kr kt (Classical.epsilon_spec ⟨_,h⟩) h _ _

lemma Tableau.constant (h : Tableau r t w c) (z : ∀ x y, stripe r t w x y = 0) (s l) :
    c s = c l := by
  obtain ⟨x,rfl⟩ := pennon_cover s
  obtain ⟨y,rfl⟩ := pennon_cover l
  exact sub_eq_zero.mp ((h.eval pq kr kt x y).symm.trans (z x y))

lemma channel {J : AddSubgroup (V p)} (colored : ∀ w ∈ J, ∃ c, Tableau r t w c) :
    Glacier.Channel q J (stripe r t) where
  add h k x y := by
    obtain ⟨_,c⟩ := colored _ h
    obtain ⟨_,d⟩ := colored _ k
    rw [(c.add d).eval pq kr kt,c.eval pq kr kt,d.eval pq kr kt,
      Pi.add_apply,Pi.add_apply,add_sub_add_comm]
  chain _ x y z := sub_add_sub_cancel ..
  line _ x y e := by simp only [stripe,pennon_eq (x := x) (y := y) e,sub_self]
  move _ h a g ga τ i b x y := by
    obtain ⟨_,c⟩ := colored _ h
    have f := c.move (gust_mem a τ b) (gust_dust ga b i kr) (gust_dust ga b i kt) 1
      (fun _ o _ u => by
        rw [dye,smul_constX,pow_one]
        exact congrArg constX (rise_fix q i ((o.cool pq).snow u).1))
    have e : (gust a τ b).ga = hereG q g := ga
    rw [gust_cv] at f
    rw [f.eval pq kr kt,c.eval pq kr kt]
    simp only [one_smul,push_pennon,Duo.inv_ga,map_inv,e,evG_hereG]
  slide _ h x y := by
    obtain ⟨_,c⟩ := colored _ h
    have f := c.move (dawn_mem q) kr.dawn_dust kt.dawn_dust q.val
      (fun _ o _ => dawn_dye (o.cool pq))
    rw [dawn_cv] at f
    rw [f.eval pq kr kt,c.eval pq kr kt]
    simp only [push_pennon,Duo.inv_ga,map_inv,dawn_ga,evG_hereG,inv_inv]
    exact (smul_sub q.val (_ : Hue) _).symm

end OAI.NumberTheory.RankCircuits.XL.Fiber
