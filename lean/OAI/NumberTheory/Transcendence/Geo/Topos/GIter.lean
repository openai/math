module

public import OAI.NumberTheory.Transcendence.Deep.Comonad.Geom

/-!
# Iterating the Godement comonad

Here and in Godement resolutions we index **starting at zero**:
`GIter A 0` is `G A`.

We expose basic operations on `GIter` for extending structures
(definitionally landing in the corresponding ones on `G` at zero
or successor). Moreover operations like (-), (+), (•) are implemented
via these primitives, for good defeq even with the iteration count
a variable.

As `G` preserves finite products, to check laws one can represent any
finite number of inputs as projections from a *single* element
(`inductionOn₂` etc.) and then combine using `map₂_map`. Or induct
on the iteration count, reducing to facts already known about `G`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Site
open CategoryTheory Opposite

universe u v
variable {S : Site.{u}}

/-- Iterated G. -/
@[implicit_reducible]
def GIter (A : S.pt → Type v) : ℕ → S.pt → Type (max u v) :=
  Nat.rec (motive := fun _ => S.pt → Type (max u v)) (G A) (fun _ X => G X)

namespace GIter

variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {X : S.pt → Type*} {p : S.pt}

@[implicit_reducible]
def map (n : ℕ) (f : ∀ p, A p → B p) : GIter A n p → GIter B n p :=
  Nat.rec (motive := fun k => ∀ p, GIter A k p → GIter B k p)
    (fun _ => G.map f) (fun _ m _ => G.map m) n p

@[implicit_reducible]
def map₂ (n : ℕ) (h : ∀ p, A p → B p → C p) :
    GIter A n p → GIter B n p → GIter C n p :=
  Nat.rec (motive := fun k => ∀ p, GIter A k p → GIter B k p → GIter C k p)
    (fun _ => G.map₂ h) (fun _ m _ => G.map₂ m) n p

@[implicit_reducible]
def global (n : ℕ) (x : ∀ p, A p) : ∀ p, GIter A n p :=
  Nat.rec (motive := fun k => ∀ p, GIter A k p)
    (G.global x) (fun _ m => G.global m) n

lemma map_zero_iter (f : ∀ p, A p → B p) :
    map (p := p) 0 f = G.map f := rfl

lemma map_succ (n : ℕ) (f : ∀ p, A p → B p) :
    map (p := p) (n+1) f = G.map (fun _ => map n f) := rfl

lemma map₂_zero_iter (h : ∀ p, A p → B p → C p) :
    map₂ (p := p) 0 h = G.map₂ h := rfl

lemma map₂_succ (n : ℕ) (h : ∀ p, A p → B p → C p) :
    map₂ (p := p) (n+1) h = G.map₂ (fun _ => map₂ n h) := rfl

lemma global_zero_iter (x : ∀ p, A p) : global 0 x = G.global x := rfl

lemma global_succ (n : ℕ) (x : ∀ p, A p) :
    global (n+1) x = G.global (global n x) := rfl

variable {n : ℕ}

lemma map_id (y : GIter A n p) : map n (fun _ x => x) y = y := by
  induction n generalizing p with
  | zero => exact G.map_id y
  | succ n ih =>
    rw [map_succ]
    simp_rw [show (fun _ => map n (fun _ x => x)) = fun (q : S.pt) (x : GIter A n q) => x from
      funext fun _ => funext ih]
    exact G.map_id _

lemma map_map (g : ∀ p, B p → C p) (f : ∀ p, A p → B p) (y : GIter A n p) :
    map n g (map n f y) = map n (fun q x => g q (f q x)) y := by
  induction n generalizing p with
  | zero => exact G.map_map g f y
  | succ n ih => simp only [map_succ, G.map_map, ih]

lemma map_const (b : ∀ q, B q) (y : GIter A n p) :
    map n (fun q _ => b q) y = global n b p := by
  induction n generalizing p with
  | zero =>
    change G A p at y
    induction y using G.inductionOn
    rw [map_zero_iter, G.map_germ, global_zero_iter]
    exact (G.global_eq_germ b _).symm
  | succ n ih =>
    change G (GIter A n) p at y
    induction y using G.inductionOn
    simp only [map_succ, G.map_germ, ih, global_succ]
    exact (G.global_eq_germ _ _).symm

lemma map₂_map (h : ∀ p, A p → B p → C p)
    (f : ∀ p, X p → A p) (g : ∀ p, X p → B p) (z : GIter X n p) :
    map₂ n h (map n f z) (map n g z) =
    map n (fun q x => h q (f q x) (g q x)) z := by
  induction n generalizing p with
  | zero =>
    change G X p at z
    induction z using G.inductionOn
    simp only [map_zero_iter, map₂_zero_iter, G.map_germ, G.map₂_germ]
  | succ n ih =>
    change G (GIter X n) p at z
    induction z using G.inductionOn
    simp only [map_succ, map₂_succ, G.map_germ, G.map₂_germ, ih]

lemma pair_proj (a : GIter A n p) (b : GIter B n p) :
    map n (fun _ => Prod.fst) (map₂ n (fun _ => Prod.mk) a b) = a ∧
    map n (fun _ => Prod.snd) (map₂ n (fun _ => Prod.mk) a b) = b := by
  induction n generalizing p with
  | zero =>
    change G A p at a
    change G B p at b
    induction a,b using G.inductionOn₂
    simp [map_zero_iter, map₂_zero_iter]
  | succ n ih =>
    change G (GIter A n) p at a
    change G (GIter B n) p at b
    induction a,b using G.inductionOn₂
    simp [map_succ, map₂_succ, ih]

@[elab_as_elim] lemma inductionOn {P : GIter A n p → Prop}
    (a : GIter A n p) (h : ∀ f (z : GIter A n p), P (map n f z)) : P a := by
  rw [← map_id a]; apply h

@[elab_as_elim] lemma inductionOn₂ {P : GIter A n p → GIter B n p → Prop}
    (a : GIter A n p) (b : GIter B n p)
    (h : ∀ f g (z : GIter (fun p => A p × B p) n p), P (map n f z) (map n g z)) :
    P a b := by
  nth_rw 1 [← (pair_proj a b).1]
  nth_rw 2 [← (pair_proj a b).2]
  apply h

@[elab_as_elim] lemma inductionOn₃ {P : GIter A n p → GIter B n p → GIter C n p → Prop}
    (a : GIter A n p) (b : GIter B n p) (c : GIter C n p)
    (h : ∀ f g k (z : GIter (fun p => A p × B p × C p) n p),
      P (map n f z) (map n g z) (map n k z)) :
    P a b c := by
  induction b,c using inductionOn₂ with | _ f g z =>
  induction a,z using inductionOn₂
  rw [map_map, map_map]
  apply h

/-! ## Groups and scalars -/

section

variable [∀ q, AddCommGroup (A q)]

instance : Zero (GIter A n p) := ⟨global n (fun _ => 0) p⟩
instance : Add (GIter A n p) := ⟨map₂ n (fun _ => (· + ·))⟩
instance : Neg (GIter A n p) := ⟨map n (fun _ => (- ·))⟩
instance : Sub (GIter A n p) := ⟨map₂ n (fun _ => (· - ·))⟩
instance : NSMul (GIter A n p) := ⟨fun r => map n (fun _ => (r • ·))⟩
instance : ZSMul (GIter A n p) := ⟨fun r => map n (fun _ => (r • ·))⟩

section
variable (f g : ∀ p, X p → A p) (z : GIter X n p)

lemma zero_map : map n (fun _ _ => 0) z = (0 : GIter A n p) := map_const _ _

lemma add_map : map n f z + map n g z = map n (fun q x => f q x + g q x) z :=
  map₂_map (fun _ => (· + ·)) f g z

lemma sub_map : map n f z - map n g z = map n (fun q x => f q x - g q x) z :=
  map₂_map (fun _ => (· - ·)) f g z

lemma neg_map : -map n f z = map n (fun q x => -f q x) z :=
  map_map (fun _ => (- ·)) f z

lemma nsmul_map (r : ℕ) : r • map n f z = map n (fun q x => r • f q x) z :=
  map_map (fun _ => (r • ·)) f z

lemma zsmul_map (r : ℤ) : r • map n f z = map n (fun q x => r • f q x) z :=
  map_map (fun _ => (r • ·)) f z

end

instance : AddCommGroup (GIter A n p) where
  add_assoc a b c := by induction a,b,c using inductionOn₃; simp [add_map, add_assoc]
  zero_add a := by
    induction a using inductionOn with | _ f z =>
    rw [← zero_map z, add_map]; simp
  add_zero a := by
    induction a using inductionOn with | _ f z =>
    rw [← zero_map z, add_map]; simp
  add_comm a b := by
    induction a,b using inductionOn₂
    simp only [add_map]; congr 1; funext; apply add_comm
  neg_add_cancel a := by induction a using inductionOn; simp [neg_map, add_map, zero_map]
  sub_eq_add_neg a b := by
    induction a,b using inductionOn₂
    rw [sub_map, neg_map, add_map]; simp [sub_eq_add_neg]
  nsmul_zero a := by induction a using inductionOn; simp [nsmul_map, zero_map]
  nsmul_succ r a := by induction a using inductionOn; simp [nsmul_map, add_map, succ_nsmul]
  zsmul_zero' a := by induction a using inductionOn; simp [zsmul_map, zero_map]
  zsmul_succ' r a := by
    induction a using inductionOn; simp only [zsmul_map, add_map]
    congr 1; funext; apply SubNegMonoid.zsmul_succ'
  zsmul_neg' r a := by
    induction a using inductionOn; simp only [zsmul_map, neg_map]
    congr 1; funext; apply SubNegMonoid.zsmul_neg'

end

section

variable (K : Type*) [Ring K] [∀ q, AddCommGroup (A q)] [∀ q, Module K (A q)]

@[implicit_reducible] def constSMul : SMul K (GIter A n p) :=
  ⟨fun r => map n (fun _ => (r • ·))⟩

attribute [local instance] constSMul

lemma scalar_map (r : K) (f : ∀ p, X p → A p) (z : GIter X n p) :
    r • map n f z = map n (fun q x => r • f q x) z :=
  map_map (fun _ => (r • ·)) f z

@[implicit_reducible]
def constModule : Module K (GIter A n p) where
  one_smul a := by induction a using inductionOn; simp [scalar_map]
  mul_smul r s a := by induction a using inductionOn; simp [scalar_map, mul_smul]
  smul_zero r := by
    let z : GIter A n p := 0
    rw [← zero_map z, scalar_map]; simp
  smul_add r a b := by induction a,b using inductionOn₂; simp [add_map, scalar_map, smul_add]
  add_smul r s a := by induction a using inductionOn; simp [add_map, scalar_map, add_smul]
  zero_smul a := by induction a using inductionOn; simp [scalar_map, zero_map]

end

@[implicit_reducible]
def mapAddHom [∀ q, AddCommGroup (A q)] [∀ q, AddCommGroup (B q)]
    (n : ℕ) (f : ∀ q, A q →+ B q) : GIter A n p →+ GIter B n p where
  toFun := map n (fun q => f q)
  map_zero' := by
    rw [← zero_map (0 : GIter A n p), map_map]
    simp [zero_map]
  map_add' a b := by induction a,b using inductionOn₂; simp [add_map, map_map]

/-! ## Associated sheaf -/

@[implicit_reducible]
def sheets (A : S.pt → Type*) (n : ℕ) : Sheets (GIter A n) :=
  Nat.casesOn n (motive := fun n => Sheets (GIter A n))
    (G.sheets A) (fun n => G.sheets (GIter A n))

lemma sheets_map (n : ℕ) (f : ∀ p, A p → B p) :
    (sheets A n).Map (sheets B n) (fun _ => map n f) := by
  cases n with
  | zero => exact G.sheets_map f
  | succ n => exact G.sheets_map (fun _ => map n f)

lemma sheets_map₂ (n : ℕ) (h : ∀ p, A p → B p → C p) :
    (sheets A n).Map₂ (sheets B n) (sheets C n) (fun _ => map₂ n h) := by
  cases n with
  | zero => exact G.sheets_map₂ h
  | succ n => exact G.sheets_map₂ (fun _ => map₂ n h)

lemma sheets_global (n : ℕ) (x : ∀ p, A p) :
    (sheets A n).Global (global n x) := by
  cases n with
  | zero => exact G.sheets_global x
  | succ n => exact G.sheets_global (global n x)

instance [∀ q, AddCommGroup (A q)] : (sheets A n).Additive where
  zero := sheets_global n _
  add := sheets_map₂ n (fun _ => (· + ·))
  neg := sheets_map n (fun _ => (- ·))

end GIter
end OAI.NumberTheory.Transcendence.Site

namespace OAI.NumberTheory.Transcendence.Geom

open Site
variable {R : Site} {S : Site} {T : Site}
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable {X : S.pt → Type*} {Y : S.pt → Type*} {Z : S.pt → Type*}
variable {p : S.pt}

variable (f : Geom S T)

@[implicit_reducible]
def it (n : ℕ) (m : ∀ p, A (f p) → X p) : GIter A n (f p) → GIter X n p :=
  Nat.rec (motive := fun k => ∀ p, GIter A k (f p) → GIter X k p)
    (fun _ => f.gOver m) (fun _ h _ => f.gOver h) n p

lemma sheets_it (n : ℕ) (m : ∀ p, A (f p) → X p) :
    (f.pullSheets (GIter.sheets A n)).Map (GIter.sheets X n) (fun _ => f.it n m) := by
  cases n with
  | zero => exact f.sheets_gOver m
  | succ n => exact f.sheets_gOver (fun _ => f.it n m)

variable {n : ℕ}

lemma it_succ (m : ∀ p, A (f p) → X p) :
    f.it (p := p) (n+1) m = f.gOver (fun _ => f.it n m) := rfl

lemma it_it (g : Geom R S) {Z : R.pt → Type*}
    (m : ∀ p, A (f p) → X p) (k : ∀ p, X (g p) → Z p)
    (p : R.pt) (x : GIter A n (f (g p))) :
    g.it n k (f.it n m x) = (f.comp g).it n (fun q a => k q (m (g q) a)) (p := p) x := by
  induction n generalizing p with
  | zero => exact f.gOver_gOver m g k p x
  | succ n ih =>
    rw [it_succ, it_succ, it_succ, f.gOver_gOver _ g _ p]
    congr 1
    funext q a
    exact ih q a

lemma id_it (k : ∀ q, A q → B q) (q : T.pt) :
    (id T).it (A := A) n k (p := q) = GIter.map n k := by
  induction n generalizing q with
  | zero => exact funext (id_gOver k q)
  | succ n ih =>
    erw [it_succ, GIter.map_succ]
    rw [show (fun q => (id T).it n k (p := q)) = fun q => GIter.map n k from funext ih]
    exact funext (id_gOver _ _)

lemma it_map (m : ∀ p, B (f p) → X p) (k : ∀ q, A q → B q)
    (a : GIter A n (f p)) :
    f.it n m (GIter.map n k a) = f.it n (fun q x => m q (k (f q) x)) a := by
  induction n generalizing p with
  | zero => exact f.gOver_map m k a
  | succ n ih =>
    rw [it_succ, GIter.map_succ, it_succ, gOver_map]
    simp only [ih]

lemma map_it (m : ∀ p, A (f p) → X p) (k : ∀ p, X p → Y p) (a : GIter A n (f p)) :
    GIter.map n k (f.it n m a) = f.it n (fun q x => k q (m q x)) a := by
  induction n generalizing p with
  | zero => exact f.map_gOver m k a
  | succ n ih =>
    rw [GIter.map_succ, it_succ, it_succ, map_gOver]
    simp only [ih]

lemma it_map₂ (m : ∀ p, A (f p) → X p) (u : ∀ p, B (f p) → Y p) (v : ∀ p, C (f p) → Z p)
    (h : ∀ q, A q → B q → C q) (k : ∀ p, X p → Y p → Z p)
    (e : ∀ p x y, v p (h (f p) x y) = k p (m p x) (u p y))
    (a : GIter A n (f p)) (b : GIter B n (f p)) :
    f.it n v (GIter.map₂ n h a b) =
      GIter.map₂ n k (f.it n m a) (f.it n u b) := by
  induction n generalizing p with
  | zero => exact f.gOver_map₂ m u v h k e a b
  | succ n ih =>
    exact f.gOver_map₂ (fun _ => f.it n m) (fun _ => f.it n u) (fun _ => f.it n v)
      (fun _ => GIter.map₂ n h) (fun _ => GIter.map₂ n k) (fun _ => ih) a b

lemma it_global (m : ∀ p, A (f p) → X p) (x : ∀ q, A q) :
    f.it n m (GIter.global n x (f p)) =
      GIter.global n (fun p => m p (x (f p))) p := by
  induction n generalizing p with
  | zero => exact f.gOver_global m x
  | succ n ih => simp [it_succ, GIter.global_succ, ih]

@[implicit_reducible]
def itAddHom [∀ q, AddCommGroup (A q)] [∀ p, AddCommGroup (X p)]
    (n : ℕ) (m : ∀ p, A (f p) →+ X p) :
    GIter A n (f p) →+ GIter X n p where
  toFun := f.it n (fun p => m p)
  map_zero' := by
    change f.it n _ (GIter.global n (fun _ => 0) _) = _
    rw [it_global]
    simp only [map_zero]
    rfl
  map_add' := f.it_map₂ _ _ _ (fun _ => (· + ·)) (fun _ => (· + ·)) (fun _ => map_add _)

end OAI.NumberTheory.Transcendence.Geom
