/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Body
public import OAI.NumberTheory.RankCircuits.Pas.PondView

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo

open Arena HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj}

variable {P : Board G}

namespace Board

def Line (P : Board G) (f : ℝˢ → G.R) (v : G.R) : Prop :=
  ∃ F : Piece G, F.integral = v ∧ (∀ t, F t = f t) ∧ (∀ t, ¬ P.g.Mod t → F t = 0)

namespace Line
variable {f g : ℝˢ → G.R} {x y : G.R}

lemma le (a : P.Line f x) (b : P.Line g y) (h : ∀ t, f t ≤ₐ[P.prec] g t) :
    x ≤ₐ[P.prec] y := by
  obtain ⟨_,rfl,e,q⟩ := a
  obtain ⟨_,rfl,d,r⟩ := b
  layer t
  by_cases m : P.g.Mod t
  · right; exact ⟨by rw [e,d]; exact h _,by rtrop [P.gap]⟩
  · left; rw [q _ m,r _ m]

lemma add (a : P.Line f x) (b : P.Line g y) : P.Line (fun t => f t + g t) (x+y) := by
  obtain ⟨F,rfl,e,q⟩ := a
  obtain ⟨H,rfl,d,r⟩ := b
  refine ⟨F+H,Piece.integral_add ..,fun t => ?_,fun t m => ?_⟩
  · change F t + H t = _
    rw [e,d]
  · change F t + H t = 0
    rw [q _ m,r _ m,add_zero]

end Line

lemma far_cut {g : Scale} {A B : X.Flag} (a : A.Fits g) (b : B.Fits g)
    (t) (m : ¬ g.Mod t) : A.cut t = B.cut t := by
  obtain ⟨_,_,a⟩ := a
  obtain ⟨_,_,b⟩ := b
  rcases le_total 0 t with p|p
  · rw [a.high (by trop), b.high (by trop)]
  · rw [a.low (by trop), b.low (by trop)]

lemma line_trace {A B : X.Flag} (a : A.Fits P.g) (b : B.Fits P.g) :
    P.Line (fun t => (A.cut t).dim - (B.cut t).dim) (A.tr - B.tr) := by
  refine ⟨A.crossDensity B (fun u v => u.dim-v.dim) (by legal),?_,?_,?_⟩
  · layer t; ring
  · intro t; rw [Flag.crossDensity_val]; ring
  · intro t m; rw [Flag.crossDensity_val,far_cut a b _ m]; ring

lemma divide {x y} (l : x ≤ₐ[P.prec] y) : x/P.m ≤ₐ[P.prec] y/P.m := by
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact l.mul_left_nonneg (by trop) (by trop)

/-- Line density realizing a real value, per unit. -/
def Gain (P : Board G) (f : ℝˢ → G.R) (x : ℝ) : Prop :=
  ∃ v, P.Line f v ∧ HasSt (v/P.m) x

namespace Gain
variable {f g : ℝˢ → G.R} {x y : ℝ}

lemma le (a : P.Gain f x) (b : P.Gain g y) (h : ∀ t, f t ≤ₐ[P.prec] g t) :
    x ≤ y := by
  obtain ⟨_,l,u⟩ := a
  obtain ⟨_,k,v⟩ := b
  exact (u.le v).mpr (by trop [divide (l.le k h)])

lemma add (a : P.Gain f x) (b : P.Gain g y) : P.Gain (fun t => f t + g t) (x+y) := by
  obtain ⟨_,l,u⟩ := a
  obtain ⟨_,k,v⟩ := b
  exact ⟨_,l.add k,by rw [add_div]; exact u.add v⟩

end Gain

def Double (P : Board G) (f : ℝˢ → ℝˢ → G.R) (x : G.R) : Prop :=
  ∃ r, P.Line r x ∧ ∀ t, P.Line (fun u => if 0 < t then 2*f (u+t) u else 0) (r t)

namespace Double
variable {f g : ℝˢ → ℝˢ → G.R} {x y : G.R}

lemma le (a : P.Double f x) (b : P.Double g y)
    (h : ∀ t u, u < t → f t u ≤ₐ[P.prec] g t u) : x ≤ₐ[P.prec] y := by
  obtain ⟨_,l,r⟩ := a
  obtain ⟨_,k,s⟩ := b
  apply l.le k
  intro t
  apply (r t).le (s t)
  intro u
  split
  · rename_i p
    exact (h _ _ (lt_add_of_pos_right u p)).mul_left_nonneg (by norm_num) (by trop)
  · exact AlmostLE.refl _


lemma add (a : P.Double f x) (b : P.Double g y) :
    P.Double (fun t u => f t u + g t u) (x+y) := by
  obtain ⟨_,l,r⟩ := a
  obtain ⟨_,k,s⟩ := b
  refine ⟨_,l.add k,fun t => ?_⟩
  convert (r t).add (s t) using 1
  funext u
  split <;> ring

end Double

lemma double_pond {A B : X.Flag} (a : A.Fits P.g) (b : B.Fits P.g) :
    P.Double (fun t u => (A.cut t).leak (B.cut u)) (A.pondSq B) := by
  refine ⟨_,⟨A.pond (Hom.id X) B,rfl,fun t => rfl,?_⟩,?_⟩

  · intro t nt
    rw [Flag.pond_val]
    layer u
    exact a.stain_eq_zero b (s := P.prec)
      (by unfold Piece.Layer.bothSmall; rtrop [P.gap]) (by rtrop [P.gap])
  · intro t
    rw [Flag.pond_val]
    refine ⟨_,rfl,fun u => ?_, fun u nu => ?_⟩
    · rw [Flag.stainRow_val,Flag.stain_id]
    · rw [Flag.stainRow_val]
      exact a.stain_eq_zero b (s := P.prec)
        (by unfold Piece.Layer.bothSmall; rtrop [P.gap]) (by rtrop [P.gap])

/-- Pond densities for the two orders of pairs of runs. -/
def Fluid (P : Board G) (f : P.K → P.K → ℝˢ → ℝˢ → G.R) (e : P.K → G.R) : Prop :=
  ∃ v : P.K → P.K → G.R,
    (∀ i j, P.Double (f i j) (v i j)) ∧ (∀ i, e i = (v i P.o + v P.o i)/P.m)

namespace Fluid
variable {f g : P.K → P.K → ℝˢ → ℝˢ → G.R} {x y : P.K → G.R}

lemma le (a : P.Fluid f x) (b : P.Fluid g y)
    (h : ∀ i j t u, f i j t u ≤ₐ[P.prec] g i j t u)
    (k) : x k ≤ₐ[P.prec] y k := by
  obtain ⟨_,d,e⟩ := a
  obtain ⟨_,q,r⟩ := b
  have l i j := (d i j).le (q i j) (fun _ _ _ => h _ _ _ _)
  rw [e,r]
  exact divide ((l _ _).add (l _ _))

lemma add (a : P.Fluid f x) (b : P.Fluid g y) :
    P.Fluid (fun i j t u => f i j t u + g i j t u) (fun k => x k + y k) := by
  obtain ⟨_,d,e⟩ := a
  obtain ⟨_,q,r⟩ := b
  exact ⟨_,fun i j => (d i j).add (q i j),fun k => by dsimp; rw [e,r]; ring⟩

end Fluid
end Board

lemma chord_eq (A B : X.Flag) : A.d B ^ 2 = A.pondSq B + B.pondSq A := by
  change _ = A.chordSq B
  rw [A.chordSq_eq,A.d_sq_pair]


namespace Body

variable (b : Body P X)

lemma gain (h : b.Ready) {f A B}
    (r : (b.car h).Seen f A) (s : (b.car h).Seen 0 B)
    (fa : A.Fits P.g) (fb : B.Fits P.g) :
    P.Gain (fun t => (A.cut t).dim - (B.cut t).dim) (b.price f) :=
  ⟨_,Board.line_trace fa fb,b.price_raw h r s⟩

lemma fluid :
    P.Fluid (fun i j t u => ((b.run i).cut t).leak ((b.run j).cut u)) b.energy := by
  refine ⟨_,fun i j => Board.double_pond (b.fit i) (b.fit j),fun k => ?_⟩
  rw [energy,chord_eq]
