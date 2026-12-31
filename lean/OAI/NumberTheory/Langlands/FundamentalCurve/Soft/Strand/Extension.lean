module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Soft.Bracket
public import Mathlib.RingTheory.Ideal.Maps

public import Mathlib.RingTheory.Flat.Tensor
public import Mathlib.RingTheory.Flat.Stability

/-! # Bracket modules: base change, filtered unions, flatness and products -/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Soft.Strand

open Function

variable {R S : Type} [CommRing R] [CommRing S]
  {A : Strand R} {B : Strand S} {f : R →+* S}

/-- Exact scalar-image base change. -/
structure Extension (A : Strand R) (B : Strand S) (f : R →+* S) : Prop where
  eq (n) : (A n).map f = B n

namespace Extension

variable (e : Extension A B f)
include e

theorem over : Over A B f where
  mem h := by rw [← e.eq]; exact Ideal.mem_map_of_mem _ h



theorem factor {n y} (h : y ∈ B n) : ∃ x ∈ A n, ∃ t, y = t * f x := by
  rw [← e.eq] at h
  change y ∈ Submodule.span S (f '' (A n)) at h
  induction h using Submodule.span_induction with
  | mem y h =>
    obtain ⟨x,h,rfl⟩ := h
    exact ⟨x,h,1,(one_mul _).symm⟩
  | zero => exact ⟨_,Ideal.zero_mem _,0,(zero_mul _).symm⟩
  | add _ _ _ _ a b =>
    obtain ⟨_,h,t,rfl⟩ := a
    obtain ⟨_,k,u,rfl⟩ := b
    obtain ⟨z,l,⟨a,rfl⟩,⟨b,rfl⟩⟩ := A.directed _ h k
    refine ⟨z,l,t*f a+u*f b,?_⟩
    rw [mul_comm z, mul_comm z, map_mul, map_mul, add_mul, mul_assoc, mul_assoc]
  | smul a _ _ h =>
    obtain ⟨x,h,t,rfl⟩ := h
    exact ⟨x,h,a*t,(mul_assoc ..).symm⟩

theorem factorMod (v : B.Mod) : ∃ t : S, ∃ w, v = t • e.over.map w := by
  obtain ⟨n,_,h,t,rfl⟩ := (eventually_pure v).exists
  obtain ⟨x,k,u,rfl⟩ := e.factor h
  rw [scale_of h (e.over.mem k) u rfl, ← e.over.br k, smul_smul]
  exact ⟨_,_,rfl⟩


variable {M : Type} [AddCommGroup M] [Module S M] (g : A.Mod →ₛₗ[f] M)

omit e in
theorem coherent {n x y} (h : x ∈ A n) (k : y ∈ A n) (t u : S)
    (p : t * f x = u * f y) :
    t^deg n • g (A.br h) = u^deg n • g (A.br k) := by
  obtain ⟨z,l,⟨a,rfl⟩,⟨b,rfl⟩⟩ := A.directed _ h k
  rw [scale_of h l a (mul_comm ..), scale_of k l b (mul_comm ..),
    map_smulₛₗ, map_smulₛₗ, smul_smul, smul_smul, map_pow, map_pow, ← mul_pow, ← mul_pow]
  rw [mul_comm z, mul_comm z, map_mul, map_mul, ← mul_assoc, ← mul_assoc] at p
  obtain ⟨v,r⟩ := divides l
  have j (m : ℕ) : (t*f a)^m * f z = (u*f b)^m * f z := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_assoc, p, mul_left_comm, ih, ← mul_assoc, ← pow_succ']
  rw [r, map_smulₛₗ, smul_smul, smul_smul, j]


/-- Quasi-coherence: universal property of the module comparison. -/
theorem lift : ∃! G : B.Mod →ₗ[S] M, ∀ v, G (e.over.map v) = g v := by
  have ex (n y) (h : y ∈ B n) :
      ∃ m, ∀ ⦃x⦄ (k : x ∈ A n) t, y = t * f x → m = t^deg n • g (A.br k) := by
    obtain ⟨x,k,t,rfl⟩ := e.factor h
    exact ⟨_,fun _ l u => coherent g k l t u⟩
  let m {n y} (h : y ∈ B n) := (ex n y h).choose
  have q {n y} (h : y ∈ B n) {x} (k : x ∈ A n) t :
      y = t * f x → m h = t^deg n • g (A.br k) := (ex n y h).choose_spec k t
  obtain ⟨G,l⟩ := exists_lift m
    (by
      intro n y h u
      obtain ⟨x,k,t,rfl⟩ := e.factor h
      rw [q ((B n).mul_mem_left u h) k (u*t) (mul_assoc ..).symm, q h k t rfl, smul_smul, mul_pow])
    (by
      intro n y h
      obtain ⟨x,k,t,rfl⟩ := e.factor h
      rw [q (B.square h) (A.square k) (t^2) (by rw [mul_pow, map_pow]), q h k t rfl,
        A.down k, map_smulₛₗ, map_pow, smul_smul, smul_smul,
        ← pow_mul, mul_comm 2, deg_succ, pow_add, mul_pow, mul_assoc, mul_comm (t^deg _)])

  have r (v) : G (e.over.map v) = g v := by
    obtain ⟨n,x,h,t,rfl⟩ := (eventually_pure v).exists
    rw [map_smulₛₗ, e.over.br, map_smul, map_smulₛₗ, l, q (e.over.mem h) h 1 (one_mul _).symm, one_pow, one_smul]
  refine ⟨G,r, fun _ p => LinearMap.ext fun v => ?_⟩
  obtain ⟨t,w,rfl⟩ := e.factorMod v
  rw [map_smul, map_smul, p w, r]



omit e

open TensorProduct

theorem baseChange [Algebra R S] (e : Extension A B (algebraMap R S)) :
    ∃ u : S ⊗[R] A.Mod ≃ₗ[S] B.Mod, ∀ t v, u (t ⊗ₜ v) = t • e.over.map v := by
  let := Module.compHom B.Mod (algebraMap R S)
  have : IsScalarTower R S B.Mod := ⟨fun x s v => by
    rw [Algebra.smul_def]
    exact mul_smul _ _ _⟩
  let f : A.Mod →ₗ[R] B.Mod := ⟨e.over.map.toAddHom, e.over.map.map_smul'⟩
  have h : IsBaseChange S f := by
    apply IsBaseChange.of_lift_unique
    intro Q _ _ _ _ g
    let : AddCommGroup Q := Module.addCommMonoidToAddCommGroup S
    let k : A.Mod →ₛₗ[algebraMap R S] Q :=
      ⟨g.toAddHom, fun t v => by rw [algebraMap_smul]; exact g.map_smul t v⟩
    obtain ⟨G,r,s⟩ := e.lift k
    exact ⟨G,LinearMap.ext r,fun _ p => s _ (fun v => DFunLike.congr_fun p v)⟩
  exact ⟨h.equiv,h.equiv_tmul⟩

end Extension


/-! ### Directed unions -/

/-- Directed union condition. -/
structure Union {ι : Type} [Preorder ι] (sub : ι → Strand R) (A : Strand R) : Prop where
  le (i) : sub i ≤ A
  union {n x} : x ∈ A n → ∃ i, x ∈ sub i n
  dir (i j : ι) : ∃ k, i ≤ k ∧ j ≤ k
  mono : Monotone sub

theorem Union.colimit {ι : Type} [Preorder ι] {sub : ι → Strand R} (s : Union sub A)
    {M : Type} [AddCommGroup M] [Module R M]
    (g : ∀ i, (sub i).Mod →ₗ[R] M)
    (compat : ∀ i j (h : i ≤ j) v, g j (incl (s.mono h) v) = g i v) :
    ∃! G : A.Mod →ₗ[R] M, ∀ i v, G (incl (s.le i) v) = g i v := by
  have c {n x} {i j} (h : x ∈ sub i n) (r : i ≤ j) :
      g i ((sub i).br h) = g j ((sub j).br (s.mono r _ h)) := by
    rw [← compat _ _ r, incl, Over.br]
  let m {n x} (h : x ∈ A n) :=
    g (s.union h).choose ((sub _).br (s.union h).choose_spec)
  have q {n x} (h : x ∈ A n) {i} (k : x ∈ sub i n) :
      m h = g i ((sub i).br k) := by
    obtain ⟨_,a,b⟩ := s.dir (s.union h).choose i
    unfold m
    rw [c _ a, c k b]
  obtain ⟨G,p⟩ := exists_lift m
    (by
      intro n x h t
      obtain ⟨i,k⟩ := s.union h
      rw [q ((A n).mul_mem_left t h) ((sub i n).mul_mem_left t k), q h k,
        (sub i).scale k, map_smul])
    (by
      intro n x h
      obtain ⟨i,k⟩ := s.union h
      rw [q (A.square h) ((sub i).square k), q h k, (sub i).down k, map_smul])
  have w (i v) : G (incl (s.le i) v) = g i v := by
    obtain ⟨n,x,h,t,rfl⟩ := (eventually_pure v).exists
    rw [map_smul, map_smul, map_smul, incl, Over.br]
    exact congrArg (t • ·) ((p (s.le i _ h)).trans (q (s.le i _ h) h))
  refine ⟨G,w, fun _ r => LinearMap.ext fun v => ?_⟩
  obtain ⟨n,x,h,t,rfl⟩ := (eventually_pure v).exists
  obtain ⟨i,k⟩ := s.union h
  have e : A.br h = incl (s.le i) ((sub i).br k) :=
    ((over (s.le i)).br k).symm
  rw [map_smul, map_smul, e, r i _, w]

open TensorProduct

theorem Regular.pair (r : A.Regular) (v w : A.Mod) :
    ∃ z, IsRegular (A.aug z) ∧ ∃ t u : R, v = t • z ∧ w = u • z := by
  obtain ⟨_,⟨_,h,t,rfl⟩,⟨_,k,u,rfl⟩⟩ :=
    ((eventually_pure v).and (eventually_pure w)).exists
  obtain ⟨_,l,a',b'⟩ := A.directed _ h k
  obtain ⟨_,m,q,d⟩ := r.divisor l
  obtain ⟨a,rfl⟩ := d.trans a'
  obtain ⟨b,rfl⟩ := d.trans b'
  rw [scale_of h m a (mul_comm ..), scale_of k m b (mul_comm ..), smul_smul, smul_smul]
  exact ⟨_, by rw [aug_br]; exact q.pow _, _,_,rfl,rfl⟩



theorem Regular.tensor (r : A.Regular) {M : Type} [AddCommGroup M] [Module R M]
    (v : M ⊗[R] A.Mod) : ∃ z, IsRegular (A.aug z) ∧ ∃ x, v = x ⊗ₜ z := by
  induction v with
  | tmul x y =>
    obtain ⟨_,q,t,_,rfl,_⟩ := r.pair y 0
    exact ⟨_,q,_,(smul_tmul ..).symm⟩
  | add _ _ a b =>
    obtain ⟨y,_,x,rfl⟩ := a
    obtain ⟨y',_,x',rfl⟩ := b
    obtain ⟨_,q,t,u,rfl,rfl⟩ := r.pair y y'
    rw [← smul_tmul, ← smul_tmul, ← add_tmul]
    exact ⟨_,q,_,rfl⟩

theorem Regular.flat (r : A.Regular) : Module.Flat R A.Mod := by
  refine Module.Flat.iff_lift_lsmul_comp_subtype_injective.mpr fun {I} _ =>
    (injective_iff_map_eq_zero _).mpr fun v => ?_
  obtain ⟨z,q,x,rfl⟩ := r.tensor v
  rw [lift.tmul]
  intro h
  have e := congrArg A.aug (show (x:R) • z = 0 from h)
  rw [map_smul, map_zero, smul_eq_mul] at e
  have : x = 0 := Subtype.ext (q.right (e.trans (zero_mul _).symm))
  rw [this, zero_tmul]

theorem Extension.flat (e : Extension A B f) (h : Module.Flat R A.Mod) :
    Module.Flat S B.Mod := by
  let := f.toAlgebra
  obtain ⟨u,_⟩ := baseChange (R := R) (S := S) e
  exact (Module.Flat.equiv_iff u).mp inferInstance

end OAI.NumberTheory.Langlands.FundamentalCurve.Soft.Strand

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Soft.Strand

open Function TensorProduct

variable {R S : Type} [CommRing R] [CommRing S]
  {A B C D E F : Strand R} {A' B' C' : Strand S}

/-- Product isomorphism characterized by the rule [x][y]=[xy]. -/
structure Product (A B C : Strand R) where
  mem {n x y} : x ∈ A n → y ∈ B n → x*y ∈ C n
  iso : A.Mod ⊗[R] B.Mod ≃ₗ[R] C.Mod
  br {n x y} (h : x ∈ A n) (k : y ∈ B n) :
    iso (A.br h ⊗ₜ B.br k) = C.br (mem h k)

namespace Product

variable (p : Product A B C)

def mul (v w) := p.iso (v ⊗ₜ w)

theorem mul_br {n x y} (h : x ∈ A n) (k : y ∈ B n) (t u : R) :
    p.mul (t • A.br h) (u • B.br k) = (t*u) • C.br (p.mem h k) := by
  unfold mul
  rw [smul_tmul, smul_smul, tmul_smul, map_smul, p.br]

theorem map {f : R →+* S} (q : Product A' B' C')
    (e : Over A A' f) (d : Over B B' f) (c : Over C C' f)
    (v w) : c.map (p.mul v w) = q.mul (e.map v) (d.map w) := by
  obtain ⟨_,⟨_,_,_,rfl⟩,_,_,_,rfl⟩ :=
    ((eventually_pure v).and (eventually_pure w)).exists
  rw [mul_br, map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, c.br, e.br, d.br, mul_br, map_mul]
  exact congrArg (_ • ·) (C'.br_congr (map_mul ..))

theorem unique (q : Product A B C) (v w) : p.mul v w = q.mul v w := by
  simpa only [Over.id] using p.map q (.refl _) (.refl _) (.refl _) v w

theorem comm (q : Product B A D) (h : C ≤ D) (v w) :
    incl h (p.mul v w) = q.mul w v := by
  obtain ⟨_,⟨_,_,_,rfl⟩,_,_,_,rfl⟩ :=
    ((eventually_pure v).and (eventually_pure w)).exists
  rw [mul_br, mul_br, map_smul, incl, Over.br, mul_comm]
  exact congrArg (_ • ·) (D.br_congr (mul_comm ..))

theorem assoc {G : Strand R} (q : Product C D E)
    (r : Product B D F) (s : Product A F G) (h : E ≤ G)
    (u v w) : incl h (q.mul (p.mul u v) w) = s.mul u (r.mul v w) := by
  obtain ⟨_,⟨_,_,_,rfl⟩,⟨_,_,_,rfl⟩,_,_,_,rfl⟩ :=
    ((eventually_pure u).and ((eventually_pure v).and (eventually_pure w))).exists
  rw [mul_br, mul_br, mul_br, mul_br, map_smul, incl, Over.br, mul_assoc]
  exact congrArg (_ • ·) (G.br_congr (mul_assoc ..))


theorem aug (v w) : C.aug (p.mul v w) = A.aug v * B.aug w := by
  obtain ⟨_,⟨_,_,_,rfl⟩,_,_,_,rfl⟩ :=
    ((eventually_pure v).and (eventually_pure w)).exists
  rw [mul_br, map_smul, map_smul, map_smul, aug_br, aug_br, aug_br, mul_pow]
  exact mul_mul_mul_comm ..

theorem transition (le : C ≤ A) (v w) :
    incl le (p.mul v w) = (B.aug w) • v := by
  obtain ⟨n,⟨x,h,t,rfl⟩,y,k,u,rfl⟩ :=
    ((eventually_pure v).and (eventually_pure w)).exists
  rw [mul_br, map_smul, incl, Over.br,
    scale_of ((over le).mem (p.mem h k)) h y (mul_comm ..),
    map_smul, aug_br, smul_eq_mul, smul_smul, smul_smul,
    mul_assoc, mul_comm t]

end Product

structure Full (A : Strand R) : Prop where
  regular : A.Regular
  range : A.aug.range = A 0

open LinearMap



theorem Full.product (a : Full A) (b : Full B) (c : Full C)
    (e : ∀ n, C n = A n * B n) : Nonempty (Product A B C) := by
  let g := (TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map A.aug B.aug)
  have m (v w) : g (v ⊗ₜ w) = A.aug v * B.aug w := by
    simp [g]
  have i : Injective g := by
    refine (injective_iff_map_eq_zero _).mpr fun z => ?_
    obtain ⟨w,q,v,rfl⟩ := b.regular.tensor z
    rw [m]; intro h
    have : v = 0 := by
      apply a.regular.injective; rw [map_zero]; exact q.right (h.trans (zero_mul _).symm)
    rw [this, zero_tmul]
  have h : g.range = C.aug.range := by
    rw [c.range, e]
    refine le_antisymm ?_ (Ideal.mul_le.mpr ?_)
    · rintro _ ⟨z,rfl⟩
      obtain ⟨_,_,_,rfl⟩ := b.regular.tensor z
      rw [m]
      exact Ideal.mul_mem_mul aug_mem aug_mem
    · rw [← a.range, ← b.range]
      rintro _ ⟨_,rfl⟩ _ ⟨_,rfl⟩
      exact ⟨_,m ..⟩
  let q := LinearEquiv.ofInjective C.aug c.regular.injective
  refine ⟨⟨fun {n} _ _ x y => by rw [e]; exact Ideal.mul_mem_mul x y,
    ((LinearEquiv.ofInjective g i).trans (.ofEq _ _ h)).trans q.symm, ?_⟩⟩
  intro n x y r s
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  simp [q, m, aug_br, mul_pow]

open TensorProduct.AlgebraTensorModule

theorem Product.extendAlgebra [Algebra R S] (p : Product A B C)
    (a : Extension A A' (algebraMap R S)) (b : Extension B B' (algebraMap R S))
    (c : Extension C C' (algebraMap R S)) : Nonempty (Product A' B' C') := by
  obtain ⟨g,g'⟩ := a.baseChange
  obtain ⟨h,h'⟩ := b.baseChange
  obtain ⟨k,k'⟩ := c.baseChange
  refine ⟨⟨?_, TensorProduct.congr g.symm h.symm ≪≫ₗ
      (distribBaseChange R S _ _).symm ≪≫ₗ p.iso.baseChange R S _ _ ≪≫ₗ k, ?_⟩⟩
  · intro n x y r s
    obtain ⟨x,r',t,rfl⟩ := a.factor r
    obtain ⟨y,s',u,rfl⟩ := b.factor s
    rw [mul_mul_mul_comm, ← map_mul]
    exact Ideal.mul_mem_left _ _ (c.over.mem (p.mem r' s'))
  · intro n x y r s
    obtain ⟨x,r',t,rfl⟩ := a.factor r
    obtain ⟨y,s',u,rfl⟩ := b.factor s
    rw [scale_of r (a.over.mem r') t rfl, scale_of s (b.over.mem s') u rfl,
      ← a.over.br r', ← b.over.br s', ← g', ← h']
    simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply,
      distribBaseChange_symm_tmul, LinearEquiv.baseChange_tmul, k', p.br, c.over.br]
    rw [← mul_pow]
    symm
    apply scale_of
    rw [mul_mul_mul_comm, map_mul]

theorem Product.extend {f : R →+* S} (p : Product A B C)
    (a : Extension A A' f) (b : Extension B B' f)
    (c : Extension C C' f) : Nonempty (Product A' B' C') := by
  let := f.toAlgebra
  exact p.extendAlgebra a b c

end OAI.NumberTheory.Langlands.FundamentalCurve.Soft.Strand
