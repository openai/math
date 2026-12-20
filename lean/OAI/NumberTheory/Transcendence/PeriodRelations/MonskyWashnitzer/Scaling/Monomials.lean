module

public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling.Cech
public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.WeakCompletion
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Monomial algebra of the ambient charts

`Kit` records projective indices, fiber indices with degrees, base ring.
`R s` is the ring of degree-zero monomials, allowing negative powers
of base coordinates in `s`.

Use the *sum of positive parts* as the degree estimate for overconvergence;
finite generation with this estimate follows from Dickson's lemma.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling

variable {ι : Type}

structure Kit where
  ι : Type
  [ord : LinearOrder ι]
  [fin : Fintype ι]
  ν : Type
  [dec : DecidableEq ν]
  [fin' : Fintype ν]
  d : ν → ℕ
  O : Type
  [ring : CommRing O]

attribute [instance] Kit.ord Kit.fin Kit.dec Kit.fin' Kit.ring

def anchor (s : Face ι) : ι := s.property.choose
lemma anchor_mem (s : Face ι) : anchor s ∈ s.val := s.property.choose_spec

namespace Kit

variable (k : Kit)

abbrev Var := k.ι ⊕ k.ν
abbrev Pow := k.Var → ℤ
def w : k.Var → ℕ := Sum.elim (fun _ => 1) k.d

def deg : k.Pow →+ ℤ where
  toFun x := ∑ v, k.w v * x v
  map_zero' := by simp
  map_add' := by simp [mul_add, Finset.sum_add_distrib]

def e (v : k.Var) : k.Pow := Pi.single v 1
abbrev ex (i : k.ι) := k.e (.inl i)

lemma e_apply (u v : k.Var) : k.e u v = if u = v then 1 else 0 := by
  simp [e,Pi.single_apply, eq_comm]

lemma deg_e (v : k.Var) : k.deg (k.e v) = k.w v := by
  cases v <;> simp [deg,e_apply]

def size (x : k.Pow) := ∑ v, (x v).toNat
lemma size_zero : k.size 0 = 0 := by simp [size]
lemma size_add (x y : k.Pow) : k.size (x+y) ≤ k.size x + k.size y := by
  rw [size,size,size, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun _ _ => by rw [Pi.add_apply]; omega

def Open (s : Face k.ι) (v : k.Var) := ∃ i ∈ s.val, Sum.inl i = v

lemma Open.mono {s t : Face k.ι} (e : s ≤ t) {v} :
    k.Open s v → k.Open t v := by
  rintro ⟨i,h,rfl⟩; exact ⟨i,e h,rfl⟩

def pos (s : Face k.ι) : AddSubmonoid k.Pow where
  carrier := {x | ∀ v, ¬ k.Open s v → 0 ≤ x v}
  zero_mem' := fun _ _ => le_rfl
  add_mem' := fun a b v h => add_nonneg (a v h) (b v h)

lemma pos_mono {s t : Face k.ι} (e : s ≤ t) : k.pos s ≤ k.pos t :=
  fun _ h _ n => h _ (n <| Open.mono k e ·)

lemma e_pos (s : Face k.ι) (v) : k.e v ∈ k.pos s :=
  fun _ _ => by rw [e_apply]; split <;> simp

lemma neg_ex {s : Face k.ι} {i} (h : i ∈ s.val) : -k.ex i ∈ k.pos s :=
  fun v n => by rw [Pi.neg_apply,ex,e_apply, ite_eq_right (fun e => n ⟨i,h,e⟩)]; simp

lemma right_pos {s : Face k.ι} {x} (h : x ∈ k.pos s) (j : k.ν) : 0 ≤ x (.inr j) :=
  h _ (by rintro ⟨i,_,e⟩; cases e)

def M (s : Face k.ι) : AddSubmonoid k.Pow := k.pos s ⊓ k.deg.ker.toAddSubmonoid

variable {s t p : Face k.ι}

lemma size_pos (x : k.M s) (h : x ≠ 0) : 0 < k.size x := by
  by_contra! n
  have neg (v) : x.val v ≤ 0 :=
    Int.toNat_eq_zero.mp (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)
      |>.mp (Nat.eq_zero_of_le_zero n) v (Finset.mem_univ v))
  have z := (Finset.sum_eq_zero_iff_of_nonpos
    (s := Finset.univ) (f := fun v => (k.w v : ℤ) * x.val v)
    (fun v _ => mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (neg v))).mp x.property.2
  apply h; apply Subtype.ext; funext v
  cases v with
  | inl i =>
    change _ = 0
    simpa only [show k.w (.inl i) = 1 from rfl,Nat.cast_one,one_mul] using
      z (.inl i) (Finset.mem_univ _)
  | inr j => exact (neg _).antisymm (k.right_pos x.property.1 _)

def Atom (x : k.M s) : Prop :=
  x ≠ 0 ∧ ¬ ∃ y z, y ≠ 0 ∧ z ≠ 0 ∧ x = y + z ∧ k.size x = k.size y + k.size z

lemma finite_atom : Set.Finite {x : k.M s | k.Atom x} := by
  let code (x : k.M s) (v : k.Var) := ((x.val v).toNat, (-x.val v).toNat)
  let rel x y := code x ≤ code y
  have w : WellQuasiOrdered rel := fun f => wellQuasiOrdered_le (code ∘ f)
  refine IsAntichain.finite_of_wellQuasiOrdered ?_ w
  rintro x ⟨xn,_⟩ y ⟨_,hy⟩ ne h
  have pair (v : k.Var) :
      (x.val v).toNat ≤ (y.val v).toNat ∧ (-x.val v).toNat ≤ (-y.val v).toNat := h v
  have hz : y.val - x.val ∈ k.M s := by
    refine ⟨fun v n => ?_, show k.deg _ = 0 from ?_⟩
    · have := y.property.1 v n
      rw [Pi.sub_apply]
      have := pair v
      omega
    · rw [map_sub, sub_eq_zero]
      exact Eq.trans y.property.2 x.property.2.symm

  let z : k.M s := ⟨_,hz⟩
  have e : y = x + z := Subtype.ext (add_sub_cancel _ _).symm
  refine hy ⟨x,z,xn,fun h => ne (by rw [e,h,add_zero]),e,?_⟩
  rw [size,size,size, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  change _ = _ + (y.val v - x.val v).toNat
  have := pair v
  omega

open AddMonoidAlgebra

abbrev R (s : Face k.ι) := AddMonoidAlgebra k.O (k.M s)
abbrev τ (s : Face k.ι) := algebraMap k.O (k.R s)
def mono (x : k.M s) : k.R s := single x 1

lemma mono_zero : k.mono (0 : k.M s) = 1 := rfl

lemma mono_add (x y : k.M s) : k.mono (x+y) = k.mono x * k.mono y := by
  simp [mono]

lemma atom_induction (P : k.M s → Prop) (zero : P 0)
    (atom : ∀ x, k.Atom x → P x)
    (add : ∀ x y : k.M s, k.size (x.val + y.val) = k.size x + k.size y →
      P x → P y → P (x+y))
    (x : k.M s) : P x := by
  induction h : k.size x.val using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hx : x = 0
    · exact hx ▸ zero
    by_cases a : k.Atom x
    · exact atom x a
    obtain ⟨y,z,ny,nz,rfl,e⟩ := not_not.mp ((not_and.mp a) hx)
    have := k.size_pos _ ny
    have := k.size_pos _ nz
    exact add y z e (ih _ (by omega) y rfl) (ih _ (by omega) z rfl)

lemma mono_deg (x : k.M s) :
    Deg (k.τ s).range (k.mono '' {x : k.M s | k.Atom x}) (k.size x) (k.mono x) := by
  induction x using k.atom_induction with
  | zero => rw [mono_zero]; exact .one
  | atom x a => exact Deg.mono (Deg.var ⟨x,a,rfl⟩) (k.size_pos x a.1)
  | add x y e p q =>
    rw [mono_add,show k.size (x+y).val = _ from e]
    exact p.mul q

lemma finiteType (s : Face k.ι) : (k.τ s).FiniteType := by
  rw [τ, RingHom.finiteType_algebraMap]

  refine ⟨Subalgebra.fg_def.mpr ⟨_, (k.finite_atom (s := s)).image k.mono,
    top_unique ?_⟩⟩
  intro a ha; clear ha
  induction a using AddMonoidAlgebra.induction_on with
  | add => exact add_mem ‹_› ‹_›
  | smul => exact Subalgebra.smul_mem _ ‹_› _
  | of x =>
    change k.mono x ∈ _
    induction x using k.atom_induction with
    | zero => rw [mono_zero]; exact one_mem _
    | atom x a => exact Algebra.subset_adjoin ⟨x,a,rfl⟩
    | add => rw [mono_add]; exact mul_mem ‹_› ‹_›

lemma ring_ext {A : Type} [CommRing A] {f g : k.R s →+* A}
    (mono : ∀ x, f (k.mono x) = g (k.mono x))
    (const : ∀ a, f (k.τ s a) = g (k.τ s a)) : f = g := by
  apply RingHom.ext
  intro x
  induction x using AddMonoidAlgebra.induction_on with
  | of x => exact mono x
  | add _ _ h g => rw [map_add,map_add,h,g]
  | smul _ _ h => rw [Algebra.smul_def,map_mul,map_mul,const,h]

def up (h : s ≤ t) : k.M s →+ k.M t where
  toFun x := ⟨x.val,k.pos_mono h x.property.1,x.property.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def r (h : s ≤ t) : k.R s →+* k.R t :=
  (mapDomainAlgHom k.O k.O (k.up h)).toRingHom

lemma r_mono (h : s ≤ t) (x : k.M s) : k.r h (k.mono x) = k.mono (k.up h x) :=
  mapDomain_single

lemma r_base (h : s ≤ t) (a) : k.r h (k.τ s a) = k.τ t a :=
  (mapDomainAlgHom ..).commutes _

lemma r_inj (h : s ≤ t) : Function.Injective (k.r h) :=
  mapDomain_injective (f := k.up h) (fun _ _ e => Subtype.ext (congrArg (fun z : k.M t => z.val) e))

lemma r_id (s) : k.r (le_refl s) = .id _ :=
  k.ring_ext (fun x => k.r_mono _ x) (k.r_base _)

lemma r_comp (h : s ≤ t) (g : t ≤ p) : (k.r g).comp (k.r h) = k.r (h.trans g) :=
  k.ring_ext (fun _ => by rw [RingHom.comp_apply,r_mono,r_mono,r_mono]; rfl)
    (fun _ => by rw [RingHom.comp_apply,r_base,r_base,r_base])

def wt : k.M s →+ ℕ where
  toFun x := ∑ j, (x.val (.inr j)).toNat
  map_zero' := by change (∑ _j : k.ν, 0) = (0:ℕ); simp
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      Int.toNat_add (k.right_pos x.property.1 j) (k.right_pos y.property.1 j)

section
variable {A : Type} [CommRing A] (u : k.O →+* A)
  (v : k.M s → A) (zero : v 0 = 1) (add : ∀ x y, v (x+y) = v x * v y)

def liftAlgebra : k.R s →+* A := by
  letI := u.toAlgebra
  exact (lift _ _ _ ⟨⟨(fun x => v (Multiplicative.toAdd x)),zero⟩,add⟩).toRingHom

lemma lift_mono (x) : k.liftAlgebra u v zero add (k.mono x) = v x := by
  let := u.toAlgebra
  simp [liftAlgebra,mono]
  rfl

lemma lift_base (x) : k.liftAlgebra u v zero add (k.τ s x) = u x := by
  let := u.toAlgebra
  exact (lift k.O A _ _).commutes _
end

def scale (c : k.O) (s : Face k.ι) : k.R s →+* k.R s :=
  k.liftAlgebra (k.τ s) (fun x => k.τ s (c ^ k.wt x) * k.mono x)
    (by rw [map_zero,pow_zero,map_one,one_mul]; exact k.mono_zero) (fun x y => by rw [map_add, pow_add, map_mul, mono_add]; ring)

lemma scale_mono (c : k.O) (x : k.M s) :
    k.scale c s (k.mono x) = k.τ s (c ^ k.wt x) * k.mono x :=
  k.lift_mono ..

lemma scale_base (c : k.O) (s) (x) : k.scale c s (k.τ s x) = k.τ s x :=
  k.lift_base ..

lemma scale_r (c : k.O) (h : s ≤ t) (x) :
    k.scale c t (k.r h x) = k.r h (k.scale c s x) :=
  RingHom.congr_fun (show (k.scale c t).comp (k.r h) = (k.r h).comp (k.scale c s)
    from k.ring_ext (fun _ => by
      rw [RingHom.comp_apply,RingHom.comp_apply,r_mono,scale_mono,scale_mono,map_mul,r_base,r_mono]; rfl)
    (fun _ => by
      rw [RingHom.comp_apply,RingHom.comp_apply,r_base,scale_base,scale_base,r_base])) x

/-- Exponent of normalized coordinate on chart s. -/
def norm (s : Face k.ι) (v : k.Var) : k.M s :=
  ⟨k.e v - k.w v • k.ex (anchor s),
    (k.pos s).add_mem (k.e_pos s v) (by
      change -(k.w v • k.ex (anchor s)) ∈ _
      rw [← smul_neg]
      exact (k.pos s).nsmul_mem (k.neg_ex (anchor_mem _)) _),
    show k.deg _ = 0 by rw [map_sub,map_nsmul,deg_e,ex,deg_e]; simp [w]⟩

abbrev ε (s : Face k.ι) (i : k.ι) := k.norm s (.inl i)

lemma εval (s : Face k.ι) (i : k.ι) :
    (k.ε s i).val = k.ex i - k.ex (anchor s) := by simp [ε,norm,w,ex]

lemma ε_anchor (s : Face k.ι) : k.ε s (anchor s) = 0 :=
  Subtype.ext ((k.εval ..).trans (sub_self _))

lemma ε_wt (s : Face k.ι) (i) : k.wt (k.ε s i) = 0 := by
  simp [wt,k.εval,ex,e_apply]

def ratio (s : Face k.ι) (i : k.ι) := k.mono (k.ε s i)

def inverse {i} (h : i ∈ s.val) : k.M s :=
  ⟨k.ex (anchor s) - k.ex i, (k.pos s).add_mem (k.e_pos _ _) (k.neg_ex h),
    show k.deg _ = 0 by rw [map_sub]; simp [ex,k.deg_e,w]⟩

lemma ratio_anchor (s) : k.ratio s (anchor s) = 1 := by
  rw [ratio,ε_anchor,mono_zero]

lemma inv_mul {i} (h : i ∈ s.val) : k.mono (k.inverse h) * k.ratio s i = 1 := by
  have e : k.inverse h + k.ε s i = 0 := Subtype.ext (by
    change _ + _ = (0 : k.Pow)
    rw [k.εval,inverse]
    exact sub_add_sub_cancel _ _ _ |>.trans (sub_self _))
  rw [ratio, ← mono_add,e,mono_zero]

lemma ratio_unit {i} (h : i ∈ s.val) : IsUnit (k.ratio s i) :=
  isUnit_iff_exists_inv'.mpr ⟨_,k.inv_mul h⟩

abbrev θe (h : s ≤ t) := k.inverse (h (anchor_mem s))
def θ (h : s ≤ t) := k.mono (k.θe h)
lemma θ_unit (h : s ≤ t) : IsUnit (k.θ h) :=
  isUnit_iff_exists_inv.mpr ⟨_,k.inv_mul _⟩

lemma r_ratio (h : s ≤ t) (i) :
    k.r h (k.ratio s i) = k.θ h * k.ratio t i := by
  rw [ratio,r_mono,θ,ratio, ← mono_add]
  apply congrArg k.mono
  apply Subtype.ext
  change (k.ε s i).val = (k.ex _ - _) + _
  rw [k.εval,k.εval]; abel

lemma θ_comp (h : s ≤ t) (g : t ≤ p) :
    k.θ g * k.r g (k.θ h) = k.θ (h.trans g) := by
  rw [θ,θ,θ,r_mono,← mono_add]
  exact congrArg k.mono (Subtype.ext (sub_add_sub_cancel _ _ _))

lemma θ_id (s) : k.θ (le_refl s) = 1 := by
  simpa only [k.ratio_anchor,map_one,mul_one] using
    (k.r_ratio (le_refl s) (anchor s)).symm

lemma scale_ratio (c : k.O) (s i) : k.scale c s (k.ratio s i) = k.ratio s i := by
  rw [ratio,scale_mono,ε_wt,pow_zero,map_one,one_mul]

lemma wt_θe (h : s ≤ t) : k.wt (k.θe h) = 0 := by
  simp [wt,θe,inverse,ex,e_apply]

lemma scale_θ (c : k.O) (h : s ≤ t) : k.scale c t (k.θ h) = k.θ h := by
  rw [θ,scale_mono,wt_θe,pow_zero,map_one,one_mul]

lemma mono_smul (x : k.M s) (n : ℕ) : k.mono (n • x) = k.mono x ^ n := by
  induction n with
  | zero => rw [zero_smul,mono_zero,pow_zero]
  | succ n ih => rw [succ_nsmul,mono_add,ih,pow_succ]

structure Adds (i : k.ι) (s t : Face k.ι) : Prop where
  le : s ≤ t
  mem : i ∈ t.val
  extra (j) : j ∈ t.val → j ∈ s.val ∨ i = j

variable {k}
lemma Adds.pos {i} (d : k.Adds i s t) {x : k.Pow} (h : x ∈ k.pos t)
    (a : i ∉ s.val → 0 ≤ x (.inl i)) :
    x ∈ k.pos s := by
  intro v n
  by_cases l : k.Open t v
  · obtain ⟨j,b,rfl⟩ := l
    rcases d.extra _ b with b|rfl
    · exact (n ⟨_,b,rfl⟩).elim
    · exact a (fun b => n ⟨_,b,rfl⟩)
  exact h _ l

lemma Adds.unit {i} (d : k.Adds i s t) :
    IsUnit (k.r d.le (k.ratio s i)) := by
  rw [r_ratio]
  exact (k.θ_unit _).mul (k.ratio_unit d.mem)

lemma Adds.clear {i} (d : k.Adds i s t) (u : k.R t) :
    ∃ n : ℕ, ∃ v, k.r d.le v = k.r d.le (k.ratio s i) ^ n * u := by
  induction u using AddMonoidAlgebra.induction_on with
  | add _ _ f g =>
    obtain ⟨a,x,h⟩ := f
    obtain ⟨b,y,e⟩ := g
    refine ⟨a+b,k.ratio s i ^ b * x + k.ratio s i ^ a * y,?_⟩
    rw [map_add,map_mul,map_pow,h,map_mul,map_pow,e,pow_add]; ring
  | smul a _ f =>
    obtain ⟨n,x,h⟩ := f
    refine ⟨n,k.τ s a * x,?_⟩
    rw [map_mul,r_base,h,Algebra.smul_def]
    exact mul_left_comm ..
  | of x =>
    let n := (-x.val (.inl i)).toNat
    let z := n • k.up d.le (k.ε s i) + x
    have p : z.val ∈ k.pos s := d.pos z.property.1 (by
      intro h
      have a : anchor s ≠ i := fun e => h (e ▸ anchor_mem s)
      change 0 ≤ (n • (k.ε s i).val + x.val) _
      simp [εval,ex,e_apply,a]
      unfold n; omega)
    let y : k.M s := ⟨_,p,z.property.2⟩
    refine ⟨n,k.mono y,?_⟩
    change _ = _ * k.mono x
    rw [ratio,r_mono,r_mono, ← mono_smul, ← mono_add]; rfl

variable (k)

/-! Negative twist: sections on a face are a copy of R, basis meaning
the corresponding power of the anchor. Keep track of the
homogeneous degree of each monomial. -/

def label (n : ℕ) (x : k.M s) : k.Pow :=
  x.val - n • k.ex (anchor s)

lemma label_pos (n) (x : k.M s) : k.label n x ∈ k.pos s :=
  (k.pos s).add_mem x.property.1 (show -(n • k.ex (anchor s)) ∈ k.pos s by
    rw [← smul_neg]
    exact (k.pos s).nsmul_mem (k.neg_ex (anchor_mem _)) _)

lemma label_degree (n) (x : k.M s) : k.deg (k.label n x) = -n := by
  have z : k.deg x.val = 0 := x.property.2
  rw [label,map_sub,map_nsmul,z]; simp [ex,deg_e,w]

lemma label_inj (n) : Function.Injective (k.label (s := s) n) :=
  fun _ _ e => Subtype.ext (sub_left_inj.mp e)

def move (n : ℕ) (h : s ≤ t) (x : k.M s) : k.M t :=
  n • k.θe h + k.up h x

lemma move_label (n) (h : s ≤ t) (x) :
    k.label n (k.move n h x) = k.label n x := by
  change n • (k.ex _ - k.ex _) + x.val - _ = x.val - _
  rw [smul_sub]; abel

lemma size_anchor (i : k.ι) (n : ℕ) : k.size (n • k.ex i) = n := by
  simp [size,ex,e_apply]

  rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]

lemma size_label (n : ℕ) (x : k.M s) :
    k.size (k.label n x) ≤ k.size x ∧
    k.size x ≤ k.size (k.label n x) + n := by
  constructor
  · exact Finset.sum_le_sum fun v _ => Int.toNat_le_toNat (by
      rw [label,Pi.sub_apply]
      exact sub_le_self _ (by simp [ex,e_apply]; split <;> simp))
  · simpa only [size_anchor,label,sub_add_cancel] using
      k.size_add (k.label n x) (n • k.ex (anchor s))

open scoped Classical in
def part (x : k.Pow) : Option k.ι :=
  if h : ∃ i, 0 ≤ x (.inl i) then some h.choose else none

lemma nonneg {x : k.Pow} {i} (e : k.part x = some i) : 0 ≤ x (.inl i) := by
  unfold part at e
  split at e
  · cases e; rename_i h; exact h.choose_spec
  · contradiction

lemma size_none (n) (x : k.M s) (e : k.part (k.label n x) = none) :
    k.size x ≤ k.wt x + n := by
  refine (k.size_label n x).2.trans (le_of_eq ?_)
  rw [size,Fintype.sum_sum_type]
  have z : ∀ i, k.label n x (.inl i) < 0 := by simpa [part] using e
  simp [Int.toNat_of_nonpos (z _).le]

  simp [wt,label,ex,e_apply]

lemma not_singleton (n : ℕ) (n0 : 0 < n) (i : k.ι) (h : ∀ j ∈ s.val, j = i)
    (x : k.M s) : k.part (k.label n x) ≠ some i := by
  intro e
  have : (0 : ℤ) ≤ k.deg (k.label n x) := Finset.sum_nonneg fun v _ =>
    mul_nonneg (Int.natCast_nonneg _) (by
      by_cases t : k.Open s v
      · obtain ⟨j,m,rfl⟩ := t
        rw [h j m]; exact k.nonneg e
      · exact k.label_pos _ _ _ t)
  rw [k.label_degree] at this
  omega

lemma retreat (n : ℕ) (i : k.ι) (d : k.Adds i s t)
    (x : k.M t) (e : k.part (k.label n x) = some i) :
    ∃ y : k.M s, k.label n y = k.label n x := by
  have h := (k.pos s).add_mem (d.pos (k.label_pos n x) (fun _ => k.nonneg e))
    ((k.pos s).nsmul_mem (k.e_pos s (.inl (anchor s))) n)
  refine ⟨⟨_,h,?_⟩,add_sub_cancel_right ..⟩
  change k.deg _ = 0
  rw [map_add,map_nsmul,label_degree,deg_e]
  simp [w]

end Kit

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling
