module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Bond
public import OAI.NumberTheory.RankCircuits.XL.Silk.Krull

/-! # A colon-power pattern -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z f g t : F} {n : ℕ}

/-- A winding colon. Usually W will have two generators. -/
structure Lace (R : Span F) (n : ℕ) (W : Span F) (f : F) : Prop where
  box : Box R
  pos : 0 < n
  one : 1 ≤ W
  ne : f ≠ 0
  eqn : R / W ^ n = R * ⌜f⌝

variable {W : Span F}

/-- Defect ideal. -/
def dart (R : Span F) (n : ℕ) (W : Span F) (f : F) : Span F :=
  (R / W) ^ n * ⌜f⁻¹⌝

namespace Lace
variable (h : Lace R n W f)
include h

lemma pocket : Pocket R (R / W) := by
  silk [h.box,h.one]

lemma mem_colon : f ∈ R / W := by
  silk [h.eqn,h.box,le_self_pow₀ h.one h.pos.ne']

lemma mem : f ∈ R := h.pocket.le h.mem_colon

lemma le_frac : W ≤ frac R := by
  silk [h.box.le_frac, h.box.safe_frac,h.mem_colon,h.mem,h.ne, f⁻¹]

lemma pow_le : (R / W) ^ n ≤ R * ⌜f⌝ := by
  rw [← h.eqn,Span.le_div,← mul_pow]
  silk [h.box]

lemma pocket_dart : Pocket R (dart R n W f) := by
  unfold dart
  silk [h.pow_le,h.pos,h.pocket]

omit h in
lemma mem_dart (hx : x ∈ R / W) : x ^ n / f ∈ dart R n W f := by
  unfold dart
  silk

lemma pay (hx : x ∈ R / W) : x ^ n / f ∈ R :=
  h.pocket_dart.le (mem_dart hx)

end Lace

lemma colon_pow_extract (one : 1 ≤ W) (d : ⌜x⌝ * (M / W) ≤ ⌜y⌝ * M) (n : ℕ) :
    ⌜x ^ n⌝ * (M / W ^ n) ≤ ⌜y ^ n⌝ * M := by
  induction n with
  | zero => silk
  | succ n ih =>
    have : ⌜x⌝ * (M / W ^ (n+1)) ≤ ⌜y⌝ * (M / W ^ n) := by
      silk [y⁻¹]
    silk

lemma PrimeAt.nak (p : PrimeAt R P) (h : FG R M) (o : Over R N)
    (hx : x ∈ R) (g : x ∉ P) (le : ⌜x⌝ * M ≤ N + P*M) :
    ∃ y ∈ R, y ∉ P ∧ ⌜y⌝ * M ≤ N := by
  have l := p.local_loc
  have w := l.nak (h.loc p) (show Over (loc R P) (loc R P * N) by silk)
    (by silk [p.loc_unit hx g])
  have z : M ≤ den N (Silk.surround R P) := by
    rw [← p.loc_mul_eq_den o]
    silk
  obtain ⟨y,⟨a,b⟩,c⟩ := h.clear p.surround o z
  exact ⟨y,a,b,c⟩

namespace Lace
variable (h : Lace R n W f)
include h

lemma detect (p : PrimeAt R P)
    (hy : y ∈ R) (g : y ∉ P) (le : ⌜y⌝ * (R / W) ≤ ⌜x⌝ * R) :
    x ^ n / f ∉ P := by
  silk [colon_pow_extract h.one le n,h.eqn,h.ne,p.outside_pow hy g n]

lemma detect_mod (p : PrimeAt R P) (nr : Noeth R R)
    (hy : y ∈ R) (g : y ∉ P) (le : ⌜y⌝ * (R / W) ≤ ⌜x⌝ * R + P * (R / W)) :
    x ^ n / f ∉ P := by
  obtain ⟨_,d,v,w⟩ := p.nak (nr.small h.pocket.over h.pocket.le) (by silk) hy g le
  exact h.detect p d v w

lemma dart_witness (p : PrimeAt R P) (g : ¬dart R n W f ≤ P) :
    ∃ x ∈ R / W, x ^ n / f ∉ P := by
  obtain ⟨k,e⟩ : ∃ k, n = k+1 := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
  subst n
  unfold dart at g
  rw [pow_succ',mul_assoc,Span.mul_le] at g
  push Not at g
  obtain ⟨x,y,hx,hy,v⟩ := g
  have r := h.pocket_dart.le
  unfold dart at r
  exact ⟨x,hx,h.detect p (by silk) v (by silk)⟩

lemma inf (k : Lace S n W f) : Lace (R ⊓ S) n W f where
  box := by silk [h.box,k.box]
  pos := h.pos
  one := h.one
  ne := h.ne
  eqn := by silk [h.eqn,k.eqn,h.ne,f⁻¹]

omit h in
lemma of_unit (r : Box R) (hn : 0 < n) (one : 1 ≤ W) (le : W ≤ R) (u : UnitAt R f) :
    Lace R n W f :=
  ⟨r,hn,one,u.ne,by silk⟩

lemma adjust {U : Span F} (one : 1 ≤ U) (w : R*U = R*W) (e : R * ⌜g⌝ = R * ⌜f⌝) :
    Lace R n U g ∧ dart R n U g = dart R n W f := by
  have r := h.box
  have hn := h.pos
  have ng : g ≠ 0 := by silk [h.ne]
  refine ⟨⟨r,hn,one,ng,?_⟩,?_⟩
  · have a := congrArg (· ^ n) w
    rw [mul_pow,mul_pow] at a
    silk [h.eqn]
  · unfold dart
    rw [show R / U = R / W by silk]
    silk [h.ne]

lemma extend (s : Box S) (le : R ≤ S)
    (flat : ∀ k : ℕ, S / W ^ k = S * (R / W ^ k)) :
    Lace S n W f ∧ dart S n W f = S * dart R n W f := by
  refine ⟨⟨s,h.pos,h.one,h.ne,by silk [flat n,h.eqn,h.box]⟩,?_⟩
  unfold dart
  rw [show S / W = S * (R / W) by simpa using flat 1, mul_pow]
  silk [h.pos]

end Lace

lemma dart_mono (le : R ≤ S) : dart R n W f ≤ dart S n W f := by
  unfold dart
  silk

end OAI.NumberTheory.RankCircuits.XL.Silk
