/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Refund
public import OAI.NumberTheory.RankCircuits.HX.RollOps

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo

open Arena HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj}

variable {P : Board G}

/-- Exact refund rule on cut leakages. -/
def Rebate (a : Body P X) (f : X ⟶ₕ Y) (c : Body P Z) : Prop :=
  ∀ i j t u, a.refund f i j t u =ₐ[P.prec] c.leak i j t u

/-- A split into head and tail. Records the head map. -/
structure Split (a : Body P X) (b : Body P Y) (c : Body P Z) (f : X ⟶ₕ Y) : Prop where
  head : Bridge a b f
  tail : ∃ g, Bridge a c g
  rebate : Rebate a f c
  price : a.Ready → ∀ {l}, PL l → a.price l = b.price l + c.price l

variable {a : Body P X} {b : Body P Y} {c : Body P Z} {f : X ⟶ₕ Y} {g : X ⟶ₕ Z}

lemma Split.super (s : Split a b c f) (k) :
    b.energy k + c.energy k ≤ₐ[P.prec] a.energy k :=
  (b.fluidity.add c.fluidity).le a.fluidity (fun i j t u => by
    trop [s.head.refund i j t u,s.rebate i j t u]) k


/-- Exact shifter realizing the tail as a suffix. -/
structure Shifter (f : X ⟶ₕ Y) (g : X ⟶ₕ Z) where
  map : X.Sub → X.Sub
  sup (U V) : map (U ⊔ V) = map U ⊔ map V
  kernel (U) : map U ≤ f.ker
  dim (U) : (map U).dim = (g.image U).dim

namespace Shifter
variable (s : Shifter f g)

lemma mono : Monotone s.map :=
  fun _ _ l => sup_eq_right.mp (by rw [← s.sup,sup_eq_right.mpr l])

lemma leak (U V) : (s.map U).leak (s.map V) = (g.image U).leak (g.image V) := by
  rw [Sub.leak_eq, Sub.leak_eq, ← s.sup, s.dim, g.image_sup, s.dim]

lemma hull {U} (l : s.map U ⊆ₐ[P.g] U) : s.map U ⊆ₐ[P.g] U ⊓ f.ker :=
  eye_into l (.of_le (s.kernel U))

lemma total {U} (l : s.map U ⊆ₐ[P.g] U) :
    (f.image U).dim + (g.image U).dim ≤ₐ[P.prec] U.dim := by
  rw [← s.dim]
  trop [P.dim_le (s.hull l),f.dim_inf_ker_add_image U]

lemma stable {U} (h : a.Generated U)
    (m : ∀ k t, s.map (a.sub k t) ⊆ₐ[P.g] a.sub k t) :
    s.map U ⊆ₐ[P.g] U := by
  induction h with
  | cut k t => exact m k t
  | sup _ _ i j => rw [s.sup]; exact eye_sup i j
  | inf _ _ i j =>
    exact eye_into ((LeAt.of_le (s.mono inf_le_left)).trans i)
      ((LeAt.of_le (s.mono inf_le_right)).trans j)

lemma split (h : Bridge a b f) (k : Bridge a c g)
    (m : ∀ i t, s.map (a.sub i t) ⊆ₐ[P.g] a.sub i t)
    (len : ∀ t, (a.base.cut t).dim ≤ₐ[P.prec] (b.base.cut t).dim + (c.base.cut t).dim) :
    Split a b c f := by
  have full (i t) :
      ((a.run i).cut t).dim ≤ₐ[P.prec]
        (f.image ((a.run i).cut t)).dim + (g.image ((a.run i).cut t)).dim := by
    have l : ((a.run i).cut t).dim ≤ₐ[P.prec] ((b.run i).cut t).dim + ((c.run i).cut t).dim := by
      rw [a.length i,b.length i,c.length i]
      exact len t
    trop [P.dim_eq (h.cut i t),P.dim_eq (k.cut i t)]
  have shift (i t) : a.sub i t ⊓ f.ker ≡ₐ[P.g] s.map (a.sub i t) := by
    symm
    apply P.equal (s.hull (m i t))
    rw [s.dim]
    unfold Body.sub
    trop [full i t, f.dim_inf_ker_add_image ((a.run i).cut t)]
  refine ⟨h,⟨g,k⟩,?_,?_⟩
  · intro i j t u
    rw [Body.refund, refund_both]
    apply AlmostEq.trans (P.leak_eq (shift i t) (shift j u))
    rw [s.leak]
    exact k.after i j t u

  · intro r l p
    have d (w) (q : PL w) : b.price w + c.price w ≤ a.price w := by
      obtain ⟨A,v,e,g⟩ := a.witness r q
      apply ((h.gain v e).add (k.gain v e)).le (a.gain r v (a.base_seen r) e (a.fit _))
      intro t
      unfold Body.base
      trop only [full P.o t,s.total (s.stable (g t) m)]
    have n := d (-l) p.neg
    rw [a.price_neg,b.price_neg,c.price_neg] at n
    linarith [d l p]


end Shifter

lemma dim_push (f : X ⟶ₕ Y) (U : X.Sub) :
    (f.image U).dim = U.dim - (U ⊓ f.ker).dim := by linarith [f.dim_inf_ker_add_image U]

def Shifter.ofEnd (u : X ⟶ₕ X) (r : u.range ≤ f.ker) (e : u.ker = g.ker) :
    Shifter f g where
  map := u.image
  sup := u.image_sup
  kernel U := (u.image_le_range U).trans r
  dim U := by rw [dim_push,dim_push,e]

variable [C.Rolls]

def Shifter.ofRoll (t) (r : X.rollIm t ≤ f.ker) (e : X.rollKer t = g.ker) :
    Shifter f g where
  map U := U.roll t
  sup U V := U.roll_sup V t
  kernel U := (Sub.roll_le_rollIm ..).trans r
  dim U := by rw [dim_push,U.dim_roll,e]

lemma split_roll (h : Bridge a b f) (k : Bridge a c g)
    (t) (r : X.rollIm t ≤ f.ker) (e : X.rollKer t = g.ker)
    (len : ∀ s, (a.base.cut s).dim ≤ₐ[P.prec] (b.base.cut s).dim + (c.base.cut s).dim) :
    Split a b c f :=
  (Shifter.ofRoll t r e).split h k (fun _ _ => .of_le (Sub.roll_le_self ..)) len
