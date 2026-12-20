module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Planes

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum

/-- A spectral ring with a horizontal decomposition.

We have a notion of admissible sums over an index `I`
(internally finite hyper-sums in the application).
Cut operators, and multiplication, preserve these sums. There are
horizontal slicing operators commuting with cuts, resolving the
identity in such a sum; each decides all standard horizontal
cuts. That permits reasoning slice-by-slice and rate-by-rate in much
the same way as if the horizontal grading were an ordinary direct sum.

Also supplied are cuts through zero (slightly displaced) on all the
tripod lines.
-/
structure Stage (K : Type) [Field K] where
  S : Scene
  T : Tripods S
  A : Type 1
  [ring : CommRing A]
  [alg : Algebra K A]
  p : Action S K A
  I : Type
  Tot : (I → A) → A → Prop
  zero : Tot (fun _ => 0) 0
  add {f x g y} : Tot f x → Tot g y → Tot (fun i => f i + g i) (x+y)
  unique {f x y} : Tot f x → Tot f y → x = y
  right {f x} : Tot f x → ∀ y, Tot (fun i => f i*y) (x*y)
  cell {f x} : Tot f x → ∀ F U, Tot (fun i => p.e F U (f i)) (p.e F U x)
  slice : I → A →ₗ[K] A
  slices x : Tot (fun i => slice i x) x
  slice_tot {f x} : Tot f x → ∀ j, Tot (fun i => slice j (f i)) (slice j x)
  slice_comm i F U : IsCell U → Function.Commute (slice i) (p.e F U)

  slice_id i x : slice i (slice i x) = slice i x
  decides i (c : ℝ) (hc : c ≠ 0) :
    (∀ x, Below (hdir S) p c (slice i x)) ∨
    (∀ x, Below (-hdir S) p (-c) (slice i x))

  /-- Cut to marker above horizontal frequency times threshold. -/
  high : Line → ℝ → A →ₗ[K] A
  high_tot {f x} : Tot f x → ∀ l t, Tot (fun i => high l t (f i)) (high l t x)
  high_slice l t i : Function.Commute (high l t) (slice i)
  high_cut l t {n : Normal S} :
    (l.tilt T t).Compatible n → ∀ {c}, c ≠ 0 → Function.Commute (high l t) (n.cut p c)
  high_high {l m : Line} : l.Compatible m →
    ∀ t u, Function.Commute (high l t) (high m u)
  high_split l t x : high l t x + high (-l) (-t) x = x
  high_bound l t x : Ceiling (l.tilt T t) p 0 (high l t x)

attribute [instance] Stage.ring Stage.alg

namespace Stage

variable {K : Type} [Field K] {R : Stage K} {x y : R.A} {f g : R.I → R.A}

/-! ## Admissible sums -/

def Regular (R : Stage K) (j : R.A → R.A) : Prop :=
  ∀ ⦃f x⦄, R.Tot f x → R.Tot (fun i => j (f i)) (j x)

lemma Tot.map (h : R.Tot f x) {j} (hj : R.Regular j) : R.Tot (fun i => j (f i)) (j x) :=
  hj h

namespace Tot

lemma eq_of (h : R.Tot f x) (h' : R.Tot g y) (e : ∀ i, f i = g i) : x = y :=
  R.unique h ((funext e).symm ▸ h')

lemma eq_zero (h : R.Tot f x) (e : ∀ i, f i = 0) : x = 0 :=
  h.eq_of R.zero e

lemma add (h : R.Tot f x) (h' : R.Tot g y) : R.Tot (fun i => f i + g i) (x+y) :=
  R.add h h'

lemma right (h : R.Tot f x) (y) : R.Tot (fun i => f i*y) (x*y) := R.right h y

lemma left (h : R.Tot f x) (y) : R.Tot (fun i => y*f i) (y*x) := by
  simpa only [mul_comm _ y] using R.right h y

lemma neg (h : R.Tot f x) : R.Tot (fun i => -f i) (-x) := by
  simpa only [mul_neg_one] using R.right h (-1)

lemma sub (h : R.Tot f x) (h' : R.Tot g y) : R.Tot (fun i => f i - g i) (x-y) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma smul (h : R.Tot f x) (c : K) : R.Tot (fun i => c • f i) (c • x) := by
  simpa only [Algebra.smul_def] using h.left (algebraMap K R.A c)

lemma slice (h : R.Tot f x) (j) :
    R.Tot (fun i => R.slice j (f i)) (R.slice j x) :=
  R.slice_tot h j

lemma high (h : R.Tot f x) (l t) :
    R.Tot (fun i => R.high l t (f i)) (R.high l t x) :=
  R.high_tot h l t

lemma cell (h : R.Tot f x) (F U) :
    R.Tot (fun i => R.p.e F U (f i)) (R.p.e F U x) :=
  R.cell h F U

lemma cut (h : R.Tot f x) (n : Normal R.S) (c : ℝ) :
    R.Tot (fun i => n.cut R.p c (f i)) (n.cut R.p c x) :=
  h.cell _ _

lemma sum {J : Type*} {f : J → R.I → R.A} {x : J → R.A} {s : Finset J}
    (h : ∀ j ∈ s, R.Tot (f j) (x j)) :
    R.Tot (fun i => ∑ j ∈ s, f j i) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using R.zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact R.add (h a (Finset.mem_insert_self ..))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Tot

/-! ## Ports: stable additive subgroups -/

structure Port (R : Stage K) where
  ok : R.A → Prop
  zero : ok 0
  addition {x y : _} : ok x → ok y → ok (x+y)
  negative {x : _} : ok x → ok (-x)
  total {f : _} {x : _} : R.Tot f x → (∀ i, ok (f i)) → ok x
  slicing {x : _} : ok x → ∀ i, ok (R.slice i x)
  cutting {x : _} {n : _} : ok x → Normal.Horizontal n → ∀ ⦃c⦄, c ≠ 0 → ok (n.cut R.p c x)

instance : CoeFun R.Port (fun _ => R.A → Prop) := ⟨Port.ok⟩

variable {P Q V : R.Port}

namespace Port

/-- Stable for tilted cuts on line l. -/
def Safe (P : R.Port) (l : Line) :=
  ∀ ⦃x⦄, P x → ∀ t, P (R.high l t x)

def All (P : R.Port) := ∀ l, P.Safe l

def Scalar (P : R.Port) := ∀ ⦃x⦄, P x → ∀ (c : K), P (c • x)

def Ideal (P : R.Port) := ∀ ⦃x⦄, P x → ∀ y, P (x*y)

def Product (P Q V : R.Port) :=
  ∀ ⦃x y⦄, P x → Q y → V (x*y)

def subgroup (P : R.Port) : AddSubgroup R.A where
  carrier := {x | P x}
  zero_mem' := P.zero
  add_mem' := P.addition
  neg_mem' := P.negative

namespace ok

lemma add (h : P x) (h' : P y) : P (x+y) := P.addition h h'

lemma neg (h : P x) : P (-x) := P.negative h

lemma sub (h : P x) (h' : P y) : P (x-y) := P.subgroup.sub_mem h h'

lemma slice (h : P x) (i) : P (R.slice i x) := P.slicing h i

lemma cut (h : P x) {n : Normal R.S} (hn : n.Horizontal) {c : ℝ} (hc : c ≠ 0) :
    P (n.cut R.p c x) :=
  P.cutting h hn hc

lemma high (h : P x) {l} (hl : P.Safe l) (t) :
    P (R.high l t x) :=
  hl h t

end ok

lemma sum (P : R.Port) {J : Type*} {f : J → R.A} {s : Finset J}
    (h : ∀ j ∈ s, P (f j)) : P (∑ j ∈ s, f j) :=
  P.subgroup.sum_mem h

lemma of_slice (P : R.Port) {x : R.A} (h : ∀ i, P (R.slice i x)) : P x :=
  P.total (R.slices x) h

lemma Safe.neg {l} (h : P.Safe l) : P.Safe (-l) := by
  intro x hx t
  have e : R.high l (-t) x + R.high (-l) t x = x := by simpa using R.high_split l (-t) x
  rw [eq_sub_of_add_eq' e]
  exact hx.sub (h hx _)

lemma Product.symm (h : P.Product Q V) : Q.Product P V := by
  intro x y hx hy
  rw [mul_comm]
  exact h hy hx

lemma Ideal.scalar (h : P.Ideal) : P.Scalar := by
  intro x hx c
  rw [Algebra.smul_def,mul_comm]
  exact h hx _

instance : Preorder R.Port where
  le P Q := ∀ ⦃x⦄, P x → Q x
  le_refl _ := fun _ => id
  le_trans _ _ _ h g := fun _ hx => g (h hx)

lemma le_def : P ≤ Q ↔ ∀ ⦃x⦄, P x → Q x := Iff.rfl

instance : OrderTop R.Port where
  top :=
    ⟨fun _ => True, trivial, by intros; trivial, by intros; trivial,
      by intros; trivial, by intros; trivial, by intros; trivial⟩
  le_top _ := fun _ _ => trivial

lemma top_all : (⊤ : R.Port).All := fun _ _ _ _ => trivial

lemma top_ideal : (⊤ : R.Port).Ideal := fun _ _ _ => trivial

lemma Ideal.product_top (h : P.Ideal) : P.Product ⊤ P := fun _ y hx _ => h hx y

def nil (R : Stage K) : R.Port where
  ok x := x = 0
  zero := rfl
  addition := by rintro _ _ rfl rfl; exact add_zero _
  negative := by rintro _ rfl; exact neg_zero
  total := Tot.eq_zero
  slicing := by rintro _ rfl i; exact map_zero _
  cutting := by rintro _ _ rfl _ _ _; exact map_zero _

instance : OrderBot R.Port where
  bot := nil R
  bot_le P := fun _ (h : _ = (0:R.A)) => h.symm ▸ P.zero

lemma bot_iff : (⊥ : R.Port) x ↔ x = 0 := Iff.rfl

lemma bot_all : (⊥ : R.Port).All := by
  intro _ x hx t
  rw [bot_iff.mp hx,map_zero]
  exact zero _

lemma bot_ideal : (⊥ : R.Port).Ideal := by
  intro x hx y
  rw [bot_iff.mp hx,zero_mul]
  exact zero _

def meet {J : Sort*} (P : J → R.Port) : R.Port where
  ok x := ∀ j, P j x
  zero j := (P j).zero
  addition hx hy j := (hx j).add (hy j)
  negative hx j := (hx j).neg
  total hf h j := (P j).total hf (fun i => h i j)
  slicing hx i j := (hx j).slice i
  cutting hx hn _ hc j := (hx j).cut hn hc

end Port

lemma Tot.port (hf : R.Tot f x) (h : ∀ i, P (f i)) : P x := P.total hf h

/-! ## Support ports -/

variable {n : Normal R.S} {c d a b t : ℝ} {l m : Line}

def under (R : Stage K) (n : Normal R.S) (c : ℝ) : R.Port where
  ok x := c ≠ 0 → n.cut R.p c x = x
  zero _ := map_zero _
  addition h g hc := by rw [map_add,h hc,g hc]
  negative h hc := by rw [map_neg,h hc]
  total hf h hc := (hf.cut n c).eq_of hf (fun i => h i hc)
  slicing h i hc := by
    unfold Normal.cut at *
    rw [← R.slice_comm _ _ _ (isCell_half _ hc) _,h hc]
  cutting h hn _ hd hc := by rw [← (hn.compat n).comm hd hc _,h hc]

lemma under_iff (hc : c ≠ 0) : R.under n c x ↔ Below n R.p c x :=
  ⟨fun h => ⟨hc,h hc⟩,fun h _ => h.eq⟩

lemma under_prod (hc : c ≠ 0) (hd : d ≠ 0) :
    (R.under n c).Product (R.under n d) (R.under n (c+d)) :=
  fun _ _ h g h0 =>
    (((under_iff hc).mp h).mul ((under_iff hd).mp g) le_rfl h0).eq

lemma under_scalar : (R.under n c).Scalar := by
  intro x h t hc
  rw [map_smul,h hc]

lemma under_safe (hm : ∀ t, (m.tilt R.T t).Compatible n) : (R.under n c).Safe m := by
  intro x h t hc
  rw [← R.high_cut _ _ (hm t) hc _, h hc]

lemma under_all (hn : n.Horizontal) : (R.under n c).All :=
  fun _ => under_safe (fun _ => (hn.compat _).symm)

def cap (R : Stage K) (n : Normal R.S) (c : ℝ) : R.Port where
  ok := Ceiling n R.p c
  zero _ _ hd := ⟨hd,map_zero _⟩
  addition h g _ e hd := ⟨hd,by rw [map_add,(h e hd).eq,(g e hd).eq]⟩
  negative h _ e hd := ⟨hd,by rw [map_neg,(h e hd).eq]⟩
  total hf h _ e hd :=
    ⟨hd,(hf.cut _ _).eq_of hf (fun i => (h i e hd).eq)⟩
  slicing h i _ e hd :=
    (h e hd).map _ (R.slice_comm _ _ _ (isCell_half _ hd)).symm
  cutting h hn _ hc _ e hd :=
    (h e hd).map _ ((hn.compat n).comm hc hd).symm

lemma cap_prod : (R.cap n c).Product (R.cap n d) (R.cap n (c+d)) :=
  fun _ _ h g => Ceiling.mul h g

lemma cap_scalar : (R.cap n c).Scalar := by
  intro x h t _ e hd
  exact ⟨hd,by rw [map_smul,(h e hd).eq]⟩

lemma cap_safe (hm : ∀ t, (m.tilt R.T t).Compatible n) : (R.cap n c).Safe m :=
  fun _ h t _ e hd => (h e hd).map _ (R.high_cut _ _ (hm t) hd).symm

lemma cap_all (hn : n.Horizontal) : (R.cap n c).All :=
  fun _ => cap_safe (fun _ => (hn.compat _).symm)

end Stage

end OAI.NumberTheory.RankCircuits.Sharp
