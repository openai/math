module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Knife
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Track
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Game

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

/-! ## Triples -/

abbrev Trio (α : Type*) := Fin 3 → α

def tray {α : Type*} (a b c : α) : Trio α := ![a,b,c]

section
variable {α : Type*}
@[simp] lemma tray0 (a b c : α) : tray a b c 0 = a := rfl
@[simp] lemma tray1 (a b c : α) : tray a b c 1 = b := rfl
@[simp] lemma tray2 (a b c : α) : tray a b c 2 = c := rfl

lemma tray_eta (x : Trio α) : tray (x 0) (x 1) (x 2) = x := by
  funext i; fin_cases i <;> rfl

lemma in_tray {a b c : α} {P : α → Prop} (ha : P a) (hb : P b) (hc : P c) :
    ∀ j, P (tray a b c j) := by
  intro j; fin_cases j
  · exact ha
  · exact hb
  · exact hc

lemma three {P : Fin 3 → Prop} (a : P 0) (b : P 1) (c : P 2) : ∀ i, P i := by
  intro i; fin_cases i
  · exact a
  · exact b
  · exact c

def Trio.total [Add α] (x : Trio α) := x 0 + (x 1 + x 2)

/-- Cyclic shift. -/
def Trio.shift (j : Fin 3) (x : Trio α) : Trio α := fun i => x (j+i)

@[simp] lemma Trio.total_shift [AddCommMonoid α] (j) (x : Trio α) :
    (x.shift j).total = x.total := by
  unfold total shift
  simp only [← add_assoc]
  refine three (P := fun j => x (j+0)+x (j+1)+x (j+2) = _) rfl ?_ ?_ j
  · exact (add_rotate _ _ _).symm
  · exact add_rotate _ _ _
end

/-- Barycenter. -/
def Trio.avg (t x : Trio ℝ) := t 0 * x 0 + (t 1 * x 1 + t 2 * x 2)

/-- Shape restriction on contributing fractions. -/
structure Interior (t : Trio ℝ) : Prop where
  nonneg i : 0 ≤ t i
  upper i : t i ≤ 0.95
  total : t.total = 1

variable {K : Type} [Field K]

namespace Stage

def corner : Knife := ⟨0.9,0.01,by cash,by cash,by cash⟩

variable {R : Stage K} (n : ℕ) (p : R.Point)

/-- Triform. -/
def tri (X : Trio R.A) :=
  p.e (X 0 * (X 1 * X 2)) -
    (corner.select n p (X 0) (X 1 * X 2) +
      (corner.select n p (X 1) (X 2 * X 0) +
        corner.select n p (X 2) (X 0 * X 1)))

namespace tri

lemma sign {x : R.A} (hx : R.Pos x) (sq : x*x = 1) :
    tri n p (fun _ => x) = (-2 : K) • p.e x := by
  rw [tri,sq,mul_one,corner.unit _ _ hx,neg_smul, two_smul K]; abel

lemma tray_eq (X : Trio R.A) : tri n p (tray (X 0) (X 1) (X 2)) = tri n p X := rfl

lemma cycle (x y z) : tri n p (tray y z x) = tri n p (tray x y z) := by
  simp only [tri,tray0,tray1,tray2,mul_comm,mul_left_comm,
    add_comm,add_left_comm]

lemma shift (X) : ∀ j, tri n p (Trio.shift j X) = tri n p X :=
  three rfl (cycle n p (X 0) (X 1) (X 2)) (cycle n p (X 2) (X 0) (X 1)).symm

lemma lin1 (y z) : R.Lin (fun x => tri n p (tray x y z)) := by
  have f := corner.form n p
  exact ((Lin.slice p.i).comp (Lin.right (y*z))).minus
    ((f.lin1 (y*z)).plus (((f.lin2 y).comp (Lin.left z)).plus
      ((f.lin2 z).comp (Lin.right y))))

lemma lin2 (x z) : R.Lin (fun y => tri n p (tray x y z)) := by
  simp_rw [← cycle n p x]
  exact lin1 n p z x

lemma lin3 (x y) : R.Lin (fun z => tri n p (tray x y z)) := by
  simp_rw [fun z => cycle n p z x y]
  exact lin1 n p x y

variable {X Y : Trio R.A}

/-- Difference telescope. -/
lemma diff (X Y : Trio R.A) :
    tri n p X - tri n p Y =
      tri n p (tray (X 0 - Y 0) (X 1) (X 2)) +
      tri n p (tray (Y 0) (X 1 - Y 1) (X 2)) +
      tri n p (tray (Y 0) (Y 1) (X 2 - Y 2)) := by
  have a := (lin1 n p (X 1) (X 2)).sub (X 0) (Y 0)
  have b := (lin2 n p (Y 0) (X 2)).sub (X 1) (Y 1)
  have c := (lin3 n p (Y 0) (Y 1)).sub (X 2) (Y 2)
  rw [a,b,c,tray_eq,tray_eq,sub_add_sub_cancel,sub_add_sub_cancel]

lemma rate (X) : R.Rate p.r (tri n p X) := by
  have add : ∀ {x y}, R.Rate p.r x → R.Rate p.r y → R.Rate p.r (x+y) :=
    fun a b => ⟨a.ge.add b.ge,a.le.add b.le⟩
  have sub : ∀ {x y}, R.Rate p.r x → R.Rate p.r y → R.Rate p.r (x-y) :=
    fun a b => ⟨a.ge.sub b.ge,a.le.sub b.le⟩
  exact sub (p.loc _) (add (corner.rate ..) (add (corner.rate ..) (corner.rate ..)))

/-- Preservation of a grading by any additive monoid. -/
lemma grade {M : Type*} [AddCommMonoid M] {B : M → R.Port}
    (st : ∀ a, (B a).Hardy) (mul : ∀ {a b}, (B a).Product (B b) (B (a+b)))
    {d : Trio M} (hx : ∀ i, B (d i) (X i)) :
    B d.total (tri n p X) := by
  have s i j k (e : d i + (d j + d k) = d.total) :
      B d.total (corner.select n p (X i) (X j * X k)) := by
    rw [← e]
    exact (corner.form n p).pass (st _) (st _) (st _) mul (hx i) (mul (hx j) (hx k))
  exact ((mul (hx 0) (mul (hx 1) (hx 2))).slice p.i).sub
    ((s 0 1 2 rfl).add
      ((s 1 2 0 (d.total_shift 1)).add (s 2 0 1 (d.total_shift 2))))

variable {d : Trio ℝ} {l : Line}

lemma ge (hx : ∀ i, R.Ge (d i) (X i)) : R.Ge d.total (tri n p X) :=
  grade n p (B := R.Ge) (fun _ => ge_all.hardy) (fun {_ _} => ge_prod) hx

lemma graded (hx : ∀ i, R.Rate (d i) (X i)) : R.Rate d.total (tri n p X) :=
  ⟨ge n p (fun i => (hx i).ge),
   grade n p (B := R.Le) (fun _ => le_all.hardy) (fun {_ _} => le_prod) (fun i => (hx i).le)⟩

lemma mark (hl : l.axis ≠ spindle) (hx : ∀ i, R.Mark l (d i) (X i)) :
    R.Mark l d.total (tri n p X) :=
  grade n p (B := R.Mark l) (fun _ => mark_hardy hl) (fun {_ _} => mark_prod) hx

lemma track {T : R.Track} {k : Trio ℕ} (hx : ∀ i, T.port (k i) (d i) (X i)) :
    T.port k.total d.total (tri n p X) :=
  grade n p (B := fun e : ℕ × ℝ => T.port e.1 e.2)
    (fun _ => (T.all _ _).hardy) (fun {_ _} => T.prod _ _ _ _)
    (d := fun i => (k i, d i)) hx

lemma ink1 {h : R.Hue} {x} (hx : h.ink x) (y z) :
    h.ink (tri n p (tray x y z)) := by
  have f := corner.form n p
  have t := h.all.hardy
  have u := Port.top_all (R := R) |>.hardy
  have m := h.ideal.product_top
  exact ((h.ideal hx (y*z)).slice p.i).sub
    ((f.pass t u t m hx trivial).add
      ((f.pass u t t m.symm (x := y) trivial (m.symm (x := z) trivial hx)).add
        (f.pass u t t m.symm (x := z) trivial (h.ideal hx y))))

lemma ink {h : R.Hue} (e : ∀ i, h.ink (X i - Y i)) :
    h.ink (tri n p X - tri n p Y) := by
  rw [diff, ← cycle n p (Y 0) (X 1 - Y 1), cycle n p (X 2 - Y 2)]
  exact ((ink1 n p (e 0) ..).add (ink1 n p (e 1) ..)).add (ink1 n p (e 2) ..)

lemma exclude (hx : ∀ i, R.Rate (d i) (X i)) (h : ∀ i, 0 ≤ d i) (e : d.total = p.r)
    (t : 0.95 * p.r < d 0) :
    tri n p X = 0 := by
  rw [tri, corner.raw n p (hx 0), corner.zero n p (hx 1), corner.zero n p (hx 2),
      add_zero,add_zero,sub_self]
  all_goals
    simp only [Knife.lo, Knife.hi, corner]
    cash [p.pos,h 1,h 2] unfold [Trio.total]

end tri

/-- Slicing all three slots. -/
def diced (i : Trio R.I) (X : Trio R.A) : Trio R.A :=
  fun j => R.slice (i j) (X j)

namespace tri

variable {X : Trio R.A} {i : Trio R.I}

lemma locate0 (hx : ∀ j, R.Pos (X j))
    (hne : tri n p (diced i X) ≠ 0) :
    ∃ a, 0 ≤ a ∧ R.At (i 0) a := by
  let Y := diced i X
  refine input (hx 0) ?_ (rate n p Y) hne ?_
  · intro e
    change Y 0 = 0 at e
    exact hne (by rw [← tray_eq n p Y,e]; exact (lin1 n p _ _).zero)
  intro c hc
  have z (j) : R.Pos (Y j) := (hx j).slice _
  simpa only [Trio.total,tray0,tray1,tray2,add_zero] using
    ge n p (X := Y) (d := tray c 0 0) (three hc (z 1) (z 2))

lemma locate (hx : ∀ j, R.Pos (X j)) (hne : tri n p (diced i X) ≠ 0) (j) :
    ∃ a, 0 ≤ a ∧ R.At (i j) a := by
  have e := locate0 (X := X.shift j) (i := i.shift j) n p (fun _ => hx _)
    (by change tri n p ((diced i X).shift j) ≠ 0; rwa [shift])
  simpa [Trio.shift] using e

/-- Fractions constraint for a contributing triple of slices. -/
lemma shape (hx : ∀ j, R.Pos (X j)) (hne : tri n p (diced i X) ≠ 0) :
    ∃ t, Interior t ∧ ∀ j, R.At (i j) (t j * p.r) := by
  choose d hd hi using locate n p hx hne
  let Y := diced i X
  have hy j : R.Rate (d j) (Y j) := hi j _
  have e := (graded n p hy).unique (rate n p _) hne
  refine ⟨fun j => d j / p.r,⟨?_,?_,?_⟩,fun j => ?_⟩
  · exact fun j => div_nonneg (hd j) p.pos.le
  · intro j
    rw [div_le_iff₀ p.pos]
    by_contra! h
    apply hne
    rw [← shift n p Y j]
    exact exclude (d := Trio.shift j d) n p (fun _ => hy _) (fun _ => hd _)
      (by rwa [Trio.total_shift]) (by simpa [Trio.shift])
  · unfold Trio.total
    dsimp only
    rw [← add_div,← add_div]
    exact (div_eq_one_iff_eq p.pos.ne').mpr e
  · rw [div_mul_cancel₀ _ p.pos.ne']; exact hi _

end tri

/-- A triple slice expansion, nested as leftmost index first. -/
def Triple (R : Stage K) (d : Trio R.I → R.A) (x : R.A) :=
  ∃ g, ∃ h : R.I → _, R.Tot g x ∧ (∀ i, R.Tot (h i) (g i)) ∧
    ∀ i j, R.Tot (fun k => d (tray i j k)) (h i j)

lemma tri.triple (X : Trio R.A) :
    R.Triple (fun i => tri n p (diced i X)) (tri n p X) :=
  ⟨_, (fun i j => tri n p (tray (R.slice i (X 0)) (R.slice j (X 1)) (X 2))),
    (lin1 n p (X 1) (X 2)).tot (R.slices (X 0)),
    fun _ => (lin2 n p _ _).tot (R.slices (X 1)),
    fun i j => (lin3 n p (R.slice i (X 0)) (R.slice j (X 1))).tot (R.slices (X 2))⟩

namespace Triple

variable {d d' : Trio R.I → R.A} {x y : R.A}

lemma port (hx : R.Triple d x) {P : R.Port} (h : ∀ i, P (d i)) : P x := by
  obtain ⟨_,_,a,b,c⟩ := hx
  exact a.port fun i => (b i).port fun j => (c i j).port fun _ => h _

lemma map (hx : R.Triple d x) {f} (hf : R.Regular f) :
    R.Triple (fun i => f (d i)) (f x) := by
  obtain ⟨_,g,a,b,c⟩ := hx
  exact ⟨_, (fun i j => f (g i j)), hf a, fun i => hf (b i), fun i j => hf (c i j)⟩

lemma sub (hx : R.Triple d x) (hy : R.Triple d' y) :
    R.Triple (fun i => d i - d' i) (x-y) := by
  obtain ⟨_,g,a,b,c⟩ := hx
  obtain ⟨_,g',u,v,w⟩ := hy
  exact ⟨_,g-g',a.sub u,fun i => (b i).sub (v i),fun i j => (c i j).sub (w i j)⟩

end Triple
end Stage

namespace Watch

variable {Ω : Type} (w : Watch K Ω) (n : ℕ) (p : w.R.Point)

abbrev triple (X : Trio (Ω → K)) : Trio w.R.A := fun j => w.e (X j)

abbrev tri (X : Trio (Ω → K)) := Stage.tri n p (w.triple X)

lemma tri_shift (X : Trio (Ω → K)) (j) : w.tri n p (X.shift j) = w.tri n p X :=
  Stage.tri.shift n p (w.triple X) j

lemma tri_eta (X : Trio (Ω → K)) : w.tri n p (tray (X 0) (X 1) (X 2)) = w.tri n p X := rfl

lemma tri_tray (x y z) :
    w.tri n p (tray x y z) = Stage.tri n p (tray (w.e x) (w.e y) (w.e z)) := rfl

variable {I : Type*} [Fintype I]

lemma tri_sum1 {x : I → Ω → K} {a} (e : ∑ i, x i = a) (y z) :
    ∑ i, w.tri n p (tray (x i) y z) = w.tri n p (tray a y z) := by
  simp only [tri_tray, ← e, map_sum]
  exact ((Stage.tri.lin1 n p (w.e y) (w.e z)).sum _ (fun i => w.e (x i))).symm

lemma tri_sum2 {y : I → Ω → K} {a} (e : ∑ i, y i = a) (x z) :
    ∑ i, w.tri n p (tray x (y i) z) = w.tri n p (tray x a z) := by
  simp only [tri_tray, ← e, map_sum]
  exact ((Stage.tri.lin2 n p (w.e x) (w.e z)).sum _ (fun i => w.e (y i))).symm

lemma tri_sum3 {z : I → Ω → K} {a} (e : ∑ i, z i = a) (x y) :
    ∑ i, w.tri n p (tray x y (z i)) = w.tri n p (tray x y a) := by
  simp only [tri_tray, ← e, map_sum]
  exact ((Stage.tri.lin3 n p (w.e x) (w.e y)).sum _ (fun i => w.e (z i))).symm

lemma tri_sum {J : Type*} [Fintype J] {X : Trio (Ω → K)}
    {x y : I → Ω → K} {z : I → I → J → Ω → K}
    (ex : ∑ i, x i = X 0) (ey : ∑ i, y i = X 1) (ez : ∀ i j, ∑ k, z i j k = X 2) :
    ∑ a : I × I × J, w.tri n p (tray (x a.1) (y a.2.1) (z a.1 a.2.1 a.2.2)) =
      w.tri n p X := by
  simp only [Fintype.sum_prod_type,w.tri_sum3 n p (ez _ _),
    w.tri_sum2 n p ey,w.tri_sum1 n p ex,tri_eta]

end Watch
end OAI.NumberTheory.RankCircuits.Sharp
