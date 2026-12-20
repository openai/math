module

public import OAI.NumberTheory.RankCircuits.XL.EC.Rig
public import OAI.NumberTheory.RankCircuits.XL.EC.Compass
public import OAI.NumberTheory.RankCircuits.XL.EC.Rein
public import OAI.NumberTheory.RankCircuits.XL.Reef.Geometry
public import OAI.NumberTheory.RankCircuits.XL.Reef.Reduction
public import Mathlib.FieldTheory.RatFunc.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Harbor

open Reef Polynomial

variable {K : Type} [Field K]

abbrev float : K[X] →+* RatFunc K := algebraMap _ _

lemma float_inj : Function.Injective (float (K := K)) :=
  IsFractionRing.injective _ _

lemma afloat {p : K[X]} {t : K} (n : p.eval t ≠ 0) : float p ≠ 0 :=
  (map_ne_zero_iff _ float_inj).mpr (by rintro rfl; simp at n)

def port (t : K) : Lagoon (RatFunc K) K where
  Res x a := ∃ p q : K[X], q.eval t ≠ 0 ∧
    x = float p/float q ∧ a = p.eval t / q.eval t
  unique' := by
    rintro x a b ⟨p,q,n,rfl,rfl⟩ ⟨r,s,m,h,rfl⟩
    rw [div_eq_div_iff (afloat n) (afloat m),← map_mul,← map_mul,float_inj.eq_iff] at h
    rw [div_eq_div_iff n m,← eval_mul,h,eval_mul]
  one := ⟨1,1,by simp,by simp,by simp⟩
  sub' := by
    rintro x y a b ⟨p,q,n,rfl,rfl⟩ ⟨r,s,m,rfl,rfl⟩
    exact ⟨p*s-q*r,q*s,by rw [eval_mul]; exact mul_ne_zero n m,
      by rw [map_sub,map_mul,map_mul,map_mul,div_sub_div _ _ (afloat n) (afloat m)],
      by rw [eval_sub,eval_mul,eval_mul,eval_mul,div_sub_div _ _ n m]⟩
  mul' := by
    rintro x y a b ⟨p,q,n,rfl,rfl⟩ ⟨r,s,m,rfl,rfl⟩
    exact ⟨p*r,q*s,by rw [eval_mul]; exact mul_ne_zero n m,
      by rw [map_mul,map_mul,div_mul_div_comm],
      by rw [eval_mul,eval_mul,div_mul_div_comm]⟩
  huge_inv := by
    intro x n
    have d : x.denom.eval t = 0 := by
      by_contra m; exact n ⟨_,_,_,m,(x.num_div_denom).symm,rfl⟩
    obtain ⟨a,b,h⟩ := x.isCoprime_num_denom
    refine ⟨x.denom,x.num,?_,?_,by simp [d]⟩
    · intro k
      simpa [d,k] using congrArg (eval t) h
    · exact (congrArg Inv.inv x.num_div_denom.symm).trans (inv_div _ _)

lemma dock (t : K) (p : K[X]) : (port t).Res (float p) (p.eval t) :=
  ⟨p,1,by simp,by simp,by simp⟩

def drift (g : K →+* K) : RatFunc K →+* RatFunc K :=
  IsFractionRing.lift (g := float.comp (mapRingHom g))
    (float_inj.comp (map_injective g g.injective))

lemma drift_float (g : K →+* K) (p : K[X]) :
    drift g (float p) = float (p.map g) :=
  IsFractionRing.lift_algebraMap _ _

lemma moored (g : K →+* K) (t : K) (e : g t = t)
    {x : RatFunc K} {a : K} (h : (port t).Res x a) : (port t).Res (drift g x) (g a) := by
  obtain ⟨p,q,n,rfl,rfl⟩ := h
  have k (p : K[X]) : (p.map g).eval t = g (p.eval t) := by rw [← eval_map_apply,e]
  exact ⟨p.map g,q.map g,by rw [k]; exact (_root_.map_ne_zero _).mpr n,
    by rw [map_div₀,drift_float,drift_float],
    by rw [map_div₀,k,k]⟩

open _root_.OAI.NumberTheory.RankCircuits.XL.EC.Star North Gal

abbrev Fiber (A B : ℚ[X]) : WeierstrassCurve (RatFunc QB) :=
  short (float (A.map (Rat.castHom QB))) (float (B.map (Rat.castHom QB)))

variable {A B : ℚ[X]}

def breeze (g : QB →+* QB) : Pt (Fiber A B) →+ Pt (Fiber A B) :=
  Pt.map (drift g) (by
    apply short_ext <;>
      simp only [Fiber,WeierstrassCurve.map_a₄,WeierstrassCurve.map_a₆,short_a,short_b,
        drift_float,map_map,show g.comp (Rat.castHom _) = Rat.castHom QB from Subsingleton.elim ..])

variable {s : ℚ} {E : WeierstrassCurve ℚ} [E.IsElliptic]

abbrev Pier (A B : ℚ[X]) (s : ℚ) (E : WeierstrassCurve ℚ) :=
  (port (s : QB)).Coast (Fiber A B) (spread E QB)

omit [E.IsElliptic] in
lemma pier [E.IsShortNF] (a : A.eval s = E.a₄) (b : B.eval s = E.a₆) :
    Pier A B s E := by
  constructor
  · simp; exact Lagoon.zero _
  · simp; exact Lagoon.zero _
  · simp; exact Lagoon.zero _
  · change (port _).Res _ (Rat.castHom _ E.a₄)
    rw [← a, ← eval_map_apply]
    exact dock _ _
  · change (port _).Res _ (Rat.castHom _ E.a₆)
    rw [← b, ← eval_map_apply]
    exact dock _ _

lemma holds (c : Pier A B s E) (g : QB →+* QB) (P : Pt (Fiber A B)) :
    c.reduce (breeze g P) = Pt.act g (c.reduce P) := by
  apply c.reduce_map
  exact moored g _ (map_ratCast _ _)

lemma aboard [Geometry] (m : Meridian A B) (c : Pier A B s E)
    (Q : Pt (spread E QB)) (hq : 5 • Q = 0) :
    ∃ P, 5 • P = 0 ∧ c.reduce P = Q := by
  obtain ⟨t⟩ := m QB
  have := c.elliptic
  have p : Pose (Fiber A B) (float t.a) (float t.b) :=
    ⟨by rw [← map_H,t.h,map_mul,map_neg,map_ofNat]; rfl,
     by rw [← map_G,t.g,map_mul,map_ofNat]; rfl⟩
  obtain ⟨g,inj⟩ := p.grid ((primitive_zeta (by decide : 5 ≠ 0)).map_of_injective
    (algebraMap QB (RatFunc QB)).injective)
  have k (x) : 5 • g x = 0 := by
    have v : 5 • x = 0 := by
      rw [nsmul_eq_mul, show ((5:ℕ) : ZMod 5 × ZMod 5) = 0 by decide,zero_mul]
    rw [← map_nsmul,v,map_zero]
  obtain ⟨x,hx⟩ := (Geometry.fibrous _).fill (by decide : 5 ≠ 0)
    (fun x => c.reduce (g x)) (by rw [Nat.card_prod,Nat.card_zmod,sq])
    (fun x y e => inj (c.reduce_inj (by norm_num) (k x) (k y) e))
    (fun x => by rw [← map_nsmul,k,map_zero]) hq
  exact ⟨_,k x,hx⟩

open scoped Matrix in
theorem ferry [Geometry] [Ledge] (m : Meridian A B) (c : Pier A B s E)
    {V : GRep p5} (h : Realizes E V)
    {D : WeierstrassCurve ℚ} [D.IsElliptic] {t : ℚ} (d : Pier A B t D) :
    ∃ W : GRep p5, Realizes D W ∧ W.bar = V.bar := by
  obtain ⟨r⟩ := h
  choose f tor spec using fun x => aboard m c _ (r.residue_kill x)
  have n : ((5:ℕ) : QB) ≠ 0 := by norm_num
  let j : Leaf p5 →+ Pt (Fiber A B) :=
    { toFun := f
      map_zero' := c.reduce_inj n (tor 0) (smul_zero _) (by rw [spec,map_zero,map_zero])
      map_add' := fun x y => c.reduce_inj n (tor _) (by rw [smul_add,tor,tor,add_zero])
        (by rw [spec,map_add,map_add,spec,spec]) }
  apply hoist V.bar (d.reduce.comp j)
  · intro x y e
    have u := d.reduce_inj n (tor x) (tor y) e
    exact r.residue_injective (by rw [← spec,← spec,u])
  · intro g x
    have u : breeze g (f x) = f (V.bar.rho g *ᵥ x) :=
      c.reduce_inj n (by rw [← map_nsmul,tor,map_zero]) (tor _)
        (by rw [holds,spec,spec,r.residue_action])
    change Pt.act _ (d.reduce (f x)) = d.reduce (f _)
    rw [← holds,u]
