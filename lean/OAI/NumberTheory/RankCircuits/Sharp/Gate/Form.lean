module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Rates

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

/-- One axis is reserved for selector cuts. -/
def spindle : Axis := 6

namespace Stage

variable {K : Type} [Field K] {R : Stage K} {x y z : R.A}
         {a b c r s : ℝ} {P Q V : R.Port} {l : Line}

structure Lin (R : Stage K) (f : R.A → R.A) : Prop where
  add x y : f (x+y) = f x + f y
  smul (s : K) x : f (s • x) = s • f x
  tot : R.Regular f

namespace Lin

variable {f g : R.A → R.A}

def linear (h : R.Lin f) : R.A →ₗ[K] R.A :=
  { toFun := f, map_add' := h.add, map_smul' := h.smul }

lemma zero (h : R.Lin f) : f 0 = 0 := map_zero h.linear
lemma neg (h : R.Lin f) (x) : f (-x) = -f x := map_neg h.linear x
lemma sub (h : R.Lin f) (x y) : f (x-y) = f x - f y := map_sub h.linear x y

lemma sum (h : R.Lin f) {J : Type*} (s : Finset J) (x : J → R.A) :
    f (∑ j ∈ s, x j) = ∑ j ∈ s, f (x j) :=
  map_sum h.linear x s

lemma of_map (f : R.A →ₗ[K] R.A) (h : R.Regular f) : R.Lin f :=
  ⟨map_add f, f.map_smul, h⟩

lemma id : R.Lin (fun x => x) := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ h => h⟩


lemma comp (hf : R.Lin f) (hg : R.Lin g) : R.Lin (fun x => f (g x)) :=
  ⟨fun x y => by simp only [hg.add,hf.add],
   fun s x => by simp only [hg.smul,hf.smul],
   fun _ _ h => hf.tot (hg.tot h)⟩

lemma nul : R.Lin (fun _ => 0) :=
  ⟨fun _ _ => (add_zero _).symm,fun _ _ => (smul_zero _).symm,fun _ _ _ => R.zero⟩

lemma plus (hf : R.Lin f) (hg : R.Lin g) : R.Lin (fun x => f x + g x) :=
  of_map (hf.linear + hg.linear) (fun _ _ h => (hf.tot h).add (hg.tot h))

lemma minus (hf : R.Lin f) (hg : R.Lin g) : R.Lin (fun x => f x - g x) :=
  of_map (hf.linear - hg.linear) (fun _ _ h => (hf.tot h).sub (hg.tot h))

lemma right (y : R.A) : R.Lin (fun x => x*y) :=
  ⟨fun x z => add_mul x z y,fun s x => smul_mul_assoc s x y,fun _ _ h => h.right y⟩

lemma left (y : R.A) : R.Lin (fun x => y*x) := by
  simp only [mul_comm y]
  exact right y

lemma high (l t) : R.Lin (R.high l t) :=
  of_map _ (fun _ _ h => h.high l t)

lemma slice (i) : R.Lin (R.slice i) :=
  of_map _ (fun _ _ h => h.slice i)

end Lin

/-- Stable on selector axis. -/
def Port.Hardy (P : R.Port) := ∀ l : Line, l.axis = spindle → P.Safe l

lemma Port.All.hardy (h : P.All) : P.Hardy := fun l _ => h l

lemma mark_hardy (hl : l.axis ≠ spindle) : (R.Mark l a).Hardy :=
  fun _ e => mark_safe (.diff (e.symm ▸ hl))

structure Blade (R : Stage K) (f : R.A → R.A) : Prop extends R.Lin f where
  pass : ∀ {P : R.Port}, P.Hardy → ∀ {x}, P x → P (f x)

namespace Blade

variable {f g : R.A → R.A}

lemma id : R.Blade (fun x => x) := ⟨.id, fun _ _ h => h⟩

lemma minus (hf : R.Blade f) (hg : R.Blade g) : R.Blade (fun x => f x - g x) :=
  ⟨hf.toLin.minus hg.toLin,fun p _ h => (hf.pass p h).sub (hg.pass p h)⟩

lemma comp (hf : R.Blade f) (hg : R.Blade g) : R.Blade (fun x => f (g x)) :=
  ⟨hf.toLin.comp hg.toLin,fun p _ h => hf.pass p (hg.pass p h)⟩

lemma high (hl : l.axis = spindle) (t) : R.Blade (R.high l t) :=
  ⟨.high l t,fun p _ h => h.high (p l hl) t⟩

lemma slice (i) : R.Blade (R.slice i) :=
  ⟨.slice i, fun _ _ h => h.slice i⟩

lemma above (hc : c ≠ 0) : R.Blade (R.above c) :=
  ⟨.of_map _ (fun _ _ h => h.above c),fun _ _ h => h.above hc⟩

lemma below (hc : c ≠ 0) : R.Blade (R.below c) :=
  ⟨.of_map _ (fun _ _ h => h.below c),fun _ _ h => h.below hc⟩

lemma slab (ha : a ≠ 0) (hb : b ≠ 0) : R.Blade (R.slab a b) :=
  (above ha).comp (below hb)

end Blade

/-- A bilinear operator suitable for selector gates. -/
structure Form (R : Stage K) (f : R.A → R.A → R.A) : Prop where
  lin1 y : R.Lin (fun x => f x y)
  lin2 x : R.Lin (f x)
  pass {P Q V : R.Port} : P.Hardy → Q.Hardy → V.Hardy → P.Product Q V →
    ∀ ⦃x y⦄, P x → Q y → V (f x y)

namespace Form

variable {f g : R.A → R.A → R.A}

lemma nul : R.Form (fun _ _ => 0) :=
  ⟨fun _ => .nul,fun _ => .nul, fun _ _ _ _ _ _ _ _ => Port.zero _⟩

lemma mul : R.Form (fun x y => x*y) :=
  ⟨Lin.right,Lin.left,fun _ _ _ h => h⟩

lemma flip (h : R.Form f) : R.Form (fun x y => f y x) :=
  ⟨h.lin2,h.lin1,fun p q v t _ _ hx hy => h.pass q p v t.symm hy hx⟩

lemma plus (hf : R.Form f) (hg : R.Form g) : R.Form (fun x y => f x y + g x y) :=
  ⟨fun y => (hf.lin1 y).plus (hg.lin1 y),fun x => (hf.lin2 x).plus (hg.lin2 x),
   fun p q v t _ _ hx hy => (hf.pass p q v t hx hy).add (hg.pass p q v t hx hy)⟩

lemma minus (hf : R.Form f) (hg : R.Form g) : R.Form (fun x y => f x y - g x y) :=
  ⟨fun y => (hf.lin1 y).minus (hg.lin1 y),fun x => (hf.lin2 x).minus (hg.lin2 x),
   fun p q v t _ _ hx hy => (hf.pass p q v t hx hy).sub (hg.pass p q v t hx hy)⟩

lemma sum {J : Type*} {f : J → R.A → R.A → R.A} (h : ∀ j, R.Form (f j))
    (s : Finset J) : R.Form (fun x y => ∑ j ∈ s, f j x y) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact nul
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).plus ih

lemma pre (hf : R.Form f) {g h} (hg : R.Blade g) (hh : R.Blade h) :
    R.Form (fun x y => f (g x) (h y)) :=
  ⟨fun _ => (hf.lin1 _).comp hg.toLin,fun _ => (hf.lin2 _).comp hh.toLin,
    fun p q v t _ _ hx hy => hf.pass p q v t (hg.pass p hx) (hh.pass q hy)⟩

lemma post (hf : R.Form f) {g} (hg : R.Blade g) : R.Form (fun x y => g (f x y)) :=
  ⟨fun _ => hg.toLin.comp (hf.lin1 _),fun _ => hg.toLin.comp (hf.lin2 _),
    fun p q v t _ _ hx hy => hg.pass v (hf.pass p q v t hx hy)⟩

lemma zero1 (hf : R.Form f) (y) : f 0 y = 0 := (hf.lin1 y).zero
lemma zero2 (hf : R.Form f) (x) : f x 0 = 0 := (hf.lin2 x).zero

lemma add1 (hf : R.Form f) (x y z) : f (x+z) y = f x y + f z y :=
  (hf.lin1 y).add _ _

lemma sub1 (hf : R.Form f) (x y z) : f (x-z) y = f x y - f z y :=
  (hf.lin1 y).sub _ _

lemma smul1 (hf : R.Form f) (c : K) (x y) : f (c • x) y = c • f x y :=
  (hf.lin1 y).smul _ _

lemma sum1 (hf : R.Form f) {J : Type*} (s : Finset J) (x : J → R.A) (y) :
    f (∑ j ∈ s, x j) y = ∑ j ∈ s, f (x j) y :=
  (hf.lin1 y).sum _ _

lemma add2 (hf : R.Form f) (x y z) : f x (y+z) = f x y + f x z :=
  (hf.lin2 x).add _ _

lemma sub2 (hf : R.Form f) (x y z) : f x (y-z) = f x y - f x z :=
  (hf.lin2 x).sub _ _

lemma smul2 (hf : R.Form f) (c : K) (x y) : f x (c • y) = c • f x y :=
  (hf.lin2 x).smul _ _

lemma sum2 (hf : R.Form f) {J : Type*} (s : Finset J) (y : J → R.A) (x) :
    f x (∑ j ∈ s, y j) = ∑ j ∈ s, f x (y j) :=
  (hf.lin2 x).sum _ _

lemma slices1 (hf : R.Form f) (x y) : R.Tot (fun i => f (R.slice i x) y) (f x y) :=
  (hf.lin1 y).tot (R.slices x)

lemma slices2 (hf : R.Form f) (x y) : R.Tot (fun i => f x (R.slice i y)) (f x y) :=
  (hf.lin2 x).tot (R.slices y)

lemma ge (hf : R.Form f) (hx : R.Ge a x) (hy : R.Ge b y) :
    R.Ge (a+b) (f x y) :=
  hf.pass ge_all.hardy ge_all.hardy ge_all.hardy ge_prod hx hy

lemma le (hf : R.Form f) (hx : R.Le a x) (hy : R.Le b y) :
    R.Le (a+b) (f x y) :=
  hf.pass le_all.hardy le_all.hardy le_all.hardy le_prod hx hy

lemma pos (hf : R.Form f) (hx : R.Pos x) (hy : R.Pos y) :
    R.Pos (f x y) :=
  hf.pass ge_all.hardy ge_all.hardy ge_all.hardy pos_prod hx hy

lemma rate (hf : R.Form f) (hx : R.Rate a x) (hy : R.Rate b y) :
    R.Rate (a+b) (f x y) :=
  ⟨hf.ge hx.ge hy.ge,hf.le hx.le hy.le⟩

lemma mark (hf : R.Form f) (hl : l.axis ≠ spindle) (hx : R.Mark l a x) (hy : R.Mark l b y) :
    R.Mark l (a+b) (f x y) :=
  hf.pass (mark_hardy hl) (mark_hardy hl) (mark_hardy hl) mark_prod hx hy

end Form

variable {i j : R.I}

lemma input (hx : R.Pos x) (hx' : R.slice i x ≠ 0)
    (hz : R.Rate r z) (hne : z ≠ 0)
    (hg : ∀ ⦃c⦄, R.Ge c (R.slice i x) → R.Ge c z) :
    ∃ a, 0 ≤ a ∧ R.At i a := by
  obtain ⟨a,ha,_,hi⟩ := locate
    (fun c h => (hx.slice i).gap (h x) hx')
    (fun c h => (hg (h x)).gap hz.le hne)
  exact ⟨a,ha,hi⟩

/-- Slice frequencies making a contribution at rate r. -/
structure Join (R : Stage K) (i j : R.I) (a b r : ℝ) : Prop where
  left : R.At i a
  right : R.At j b
  nn1 : 0 ≤ a
  nn2 : 0 ≤ b
  eq : a + b = r

lemma Join.flip (h : R.Join i j a b r) : R.Join j i b a r :=
  ⟨h.right,h.left,h.nn2,h.nn1,(add_comm ..).trans h.eq⟩

namespace Form

variable {f : R.A → R.A → R.A}

lemma join (hf : R.Form f) (hx : R.Pos x) (hy : R.Pos y)
    (hr : R.Rate r (f (R.slice i x) (R.slice j y)))
    (ne : f (R.slice i x) (R.slice j y) ≠ 0) : ∃ a b, R.Join i j a b r := by
  obtain ⟨a,ha,hi⟩ := input (i := i) hx (fun e => ne (by rw [e,hf.zero1])) hr ne
    (fun _ h => by simpa only [add_zero] using hf.ge h (hy.slice j))
  obtain ⟨b,hb,hj⟩ := input (i := j) hy (fun e => ne (by rw [e,hf.zero2])) hr ne
    (fun _ h => by simpa only [zero_add] using hf.ge (hx.slice i) h)
  exact ⟨a,b,hi,hj,ha,hb,(hf.rate (hi x) (hj y)).unique hr ne⟩

end Form

/-- A double slice expansion. -/
structure Double (R : Stage K) (r : ℝ) (f : R.I → R.I → R.A) (x : R.A) : Prop where
  total : ∃ g, R.Tot g x ∧ ∀ i, R.Tot (f i) (g i)
  support : ∀ i j, (¬ ∃ a b, R.Join i j a b r) → f i j = 0

lemma Form.double {f : R.A → R.A → R.A} (hf : R.Form f)
    (hr : ∀ x y, R.Rate r (f x y)) (hx : R.Pos x) (hy : R.Pos y) :
    R.Double r (fun i j => f (R.slice i x) (R.slice j y)) (f x y) where
  total := ⟨_,hf.slices1 ..,fun _ => hf.slices2 ..⟩
  support _ _ hn := by_contra fun ne => hn (hf.join hx hy (hr ..) ne)

namespace Double

variable {f g : R.I → R.I → R.A}

lemma eq_of (hf : R.Double r f x) (hg : R.Double r g y)
    (h : ∀ i j a b, R.Join i j a b r → f i j = g i j) : x = y := by
  obtain ⟨_,p,q⟩ := hf.total
  obtain ⟨_,p',q'⟩ := hg.total
  refine p.eq_of p' (fun i => (q i).eq_of (q' i) (fun j => ?_))
  by_cases hj : ∃ a b, R.Join i j a b r
  · obtain ⟨a,b,hj⟩ := hj
    exact h i j _ _ hj
  · rw [hf.support i j hj, hg.support i j hj]

lemma port (hf : R.Double r f x) (h : ∀ i j a b, R.Join i j a b r → P (f i j)) : P x := by
  obtain ⟨_,p,q⟩ := hf.total
  refine p.port (fun i => (q i).port (fun j => ?_))
  by_cases hj : ∃ a b, R.Join i j a b r
  · obtain ⟨a,b,hj⟩ := hj
    exact h i j _ _ hj
  · rw [hf.support i j hj]
    exact P.zero

lemma sub (hf : R.Double r f x) (hg : R.Double r g y) :
    R.Double r (fun i j => f i j - g i j) (x-y) where
  total := by
    obtain ⟨_,p,q⟩ := hf.total
    obtain ⟨_,p',q'⟩ := hg.total
    exact ⟨_,p.sub p',fun i => (q i).sub (q' i)⟩
  support i j h := sub_eq_zero.mpr ((hf.support i j h).trans (hg.support i j h).symm)

lemma sum {J : Type*} {f : J → R.I → R.I → R.A} {x : J → R.A}
    (h : ∀ k, R.Double r (f k) (x k)) (s : Finset J) :
    R.Double r (fun i j => ∑ k ∈ s, f k i j) (∑ k ∈ s, x k) where
  total := by
    choose g p q using fun k => (h k).total
    exact ⟨_, Tot.sum (fun k _ => p k),fun i => Tot.sum (fun k _ => q k i)⟩
  support i j hj := Finset.sum_eq_zero (fun k _ => (h k).support i j hj)

end Double

end Stage
end OAI.NumberTheory.RankCircuits.Sharp
