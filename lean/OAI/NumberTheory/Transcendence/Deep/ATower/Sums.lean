module

public import OAI.NumberTheory.Transcendence.Geo.Cx.FilteredColimit
public import OAI.NumberTheory.Transcendence.Geo.Topos.CxSh
import OAI.NumberTheory.Transcendence.Deep.Comonad.Algebra
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod

/-!
# Direct sums and scalar extension for adic cohomology

`IsSum f` means an abelian group is a direct sum via a given family
(all summands the same here). Elementary finite relations API, suited
to the finite idempotents viewpoint on direct-sum continuity. Also,
p-adic basis lifting, and tensor criteria for finite-level comparisons.

See `IsModBasis` for additive basis lifting and tensor criteria.
`ShSum` and `ShSum.isEColim` for the input to direct-sum continuity
in sheaf cohomology: canonical projector filtered colimit on any
family of sheaf complex morphisms exhibiting degreewise direct sum
at each point, using only endomorphisms of the given complex.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open Function Finsupp

variable {ι A B : Type*} [AddCommGroup A] [AddCommGroup B]

def IsSum (f : ι → A →+ B) : Prop := Bijective (liftAddHom f)

namespace IsSum

variable {f : ι → A →+ B}

def repr (h : IsSum f) : B ≃+ (ι →₀ A) :=
  (AddEquiv.ofBijective _ h).symm

@[simp] lemma repr_eq (h : IsSum f) (i) (x) :
    h.repr (f i x) = single i x := by
  rw [← liftAddHom_apply_single]
  exact h.repr.apply_symm_apply _

def proj (h : IsSum f) (i : ι) : B →+ A :=
  (applyAddHom i).comp h.repr.toAddMonoidHom

lemma proj_eq (h : IsSum f) (i) (x) : h.proj i x = h.repr x i := rfl

@[simp] lemma proj_self (h : IsSum f) (i) (x) : h.proj i (f i x) = x := by
  simp [proj_eq]

lemma proj_other (h : IsSum f) {i j} (hne : i ≠ j) (x) : h.proj i (f j x) = 0 := by
  rw [proj_eq, repr_eq, single_eq_of_ne hne]

lemma ext (h : IsSum f) {x y} (he : ∀ i, h.proj i x = h.proj i y) : x = y :=
  h.repr.injective (Finsupp.ext he)

lemma expand (h : IsSum f) (x : B) :
    ∃ s : Finset ι, x = ∑ i ∈ s, f i (h.proj i x) :=
  ⟨(h.repr x).support, (h.repr.symm_apply_apply x).symm⟩

lemma span (h : IsSum f) (x : B) :
    ∃ (s : Finset ι) (a : ι → A), x = ∑ i ∈ s, f i (a i) := by
  obtain ⟨s,e⟩ := h.expand x
  exact ⟨s,fun i => h.proj i x,e⟩

lemma indep_of_split (g : ι → B →+ A)
    (self : ∀ i x, g i (f i x) = x) (other : ∀ i j, i ≠ j → ∀ x, g i (f j x) = 0)
    (s : Finset ι) (a : ι → A) (e : ∑ i ∈ s, f i (a i) = 0) (i) (hi : i ∈ s) :
    a i = 0 := by
  replace e := congrArg (g i) e
  rw [map_zero, map_sum, Finset.sum_eq_single_of_mem i hi
    (fun j _ h => other i j (Ne.symm h) _), self] at e
  exact e

lemma indep (h : IsSum f) (s : Finset ι) (a : ι → A) (e : ∑ i ∈ s, f i (a i) = 0) :
    ∀ i ∈ s, a i = 0 :=
  indep_of_split h.proj h.proj_self (fun _ _ => h.proj_other) s a e

lemma mk (span : ∀ x, ∃ (s : Finset ι) (a : ι → A), x = ∑ i ∈ s, f i (a i))
    (indep : ∀ (s : Finset ι) (a : ι → A), ∑ i ∈ s, f i (a i) = 0 → ∀ i ∈ s, a i = 0) :
    IsSum f := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x e => ?_
    ext i
    by_contra hi
    exact hi (indep x.support x e i (mem_support_iff.mpr hi))
  · intro y
    obtain ⟨s,a,rfl⟩ := span y
    exact ⟨∑ i ∈ s, single i (a i), by rw [map_sum]; simp only [liftAddHom_apply_single]⟩

lemma of_split (g : ι → B →+ A)
    (self : ∀ i x, g i (f i x) = x) (other : ∀ i j, i ≠ j → ∀ x, g i (f j x) = 0)
    (expand : ∀ x, ∃ s : Finset ι, x = ∑ i ∈ s, f i (g i x)) :
    IsSum f := by
  refine mk (fun x => ?_) (indep_of_split g self other)
  obtain ⟨s,e⟩ := expand x
  exact ⟨s,fun i => g i x,e⟩

variable {A' B' : Type*} [AddCommGroup A'] [AddCommGroup B']
variable {f' : ι → A' →+ B'}

lemma square_proj (h : IsSum f) (h' : IsSum f')
    (v : B →+ B') (u : A →+ A') (e : ∀ i x, v (f i x) = f' i (u x)) (i) (x) :
    h'.proj i (v x) = u (h.proj i x) := by
  obtain ⟨s,a,rfl⟩ := h.span x
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e]
  by_cases he : i = j
  · subst j; simp
  · rw [proj_other h' he, proj_other h he, map_zero]

lemma square_bijective (h : IsSum f) (h' : IsSum f')
    (v : B →+ B') (u : A →+ A') (e : ∀ i x, v (f i x) = f' i (u x)) (hu : Bijective u) :
    Bijective v := by
  constructor
  · intro x y hxy
    refine h.ext fun i => hu.1 ?_
    rw [← square_proj h h' v u e, ← square_proj h h' v u e, hxy]
  · intro y
    obtain ⟨s,b,rfl⟩ := h'.span y
    choose a ha using fun i => hu.2 (b i)
    exact ⟨∑ i ∈ s, f i (a i), by simp [e,ha]⟩

lemma transport (h : IsSum f)
    (v : B →+ B') (u : A →+ A') (e : ∀ i x, v (f i x) = f' i (u x))
    (hv : Bijective v) (hu : Surjective u) : IsSum f' := by
  refine mk ?_ ?_
  · intro x
    obtain ⟨x,rfl⟩ := hv.2 x
    obtain ⟨s,a,rfl⟩ := h.span x
    exact ⟨s,fun i => u (a i),by simp [e]⟩
  · intro s a he i hi
    choose b hb using fun i => hu (a i)
    rw [← hb,h.indep s b (hv.1 (by simp [e,hb,he])) i hi,map_zero]

lemma subsingleton [Subsingleton A] [Subsingleton B] (f : ι → A →+ B) : IsSum f :=
  mk (fun _ => ⟨∅, 0, Subsingleton.elim ..⟩) (fun _ _ _ _ _ => Subsingleton.elim ..)

def lift (h : IsSum f) (g : ι → A →+ A') : B →+ A' :=
  (liftAddHom g).comp h.repr.toAddMonoidHom

@[simp] lemma lift_apply (h : IsSum f) (g : ι → A →+ A') (i) (x) :
    h.lift g (f i x) = g i x := by
  change liftAddHom g (h.repr _) = _
  rw [repr_eq, liftAddHom_apply_single]

end IsSum

/-! ## Cyclic maps -/

variable {m n p : ℕ}

lemma cyclic_ext {f g : ZMod n →+ A} (e : f 1 = g 1) : f = g := by
  refine AddMonoidHom.ext fun a => ?_
  rw [← ZMod.intCast_zmod_cast a]
  simpa [zsmul_eq_mul] using
    (show f ((a.cast : ℤ) • 1) = g ((a.cast : ℤ) • 1) by rw [map_zsmul,map_zsmul,e])

/-- Map from ZMod into a group of bounded exponent. -/
def cycMap (ha : ∀ a : A, n • a = 0) : A →+ (ZMod n →+ A) :=
  letI := AddCommGroup.zmodModule ha
  { toFun := fun a => {
      toFun := fun z => z • a
      map_zero' := zero_smul ..
      map_add' := fun _ _ => add_smul ..
    }
    map_zero' := AddMonoidHom.ext fun _ => smul_zero ..
    map_add' := fun _ _ => AddMonoidHom.ext fun _ => smul_add .. }

@[simp] lemma cycMap_int (ha : ∀ a : A, n • a = 0) (a) (z : ℤ) :
    cycMap ha a z = z • a :=
  letI := AddCommGroup.zmodModule ha
  Int.cast_smul_eq_zsmul (ZMod n) ..

@[simp] lemma cycMap_one (ha : ∀ a : A, n • a = 0) (a) :
    cycMap ha a 1 = a := by simpa using cycMap_int ha a 1

/-! ## Elementary lifting through powers -/

/-- A family lifting an additive basis modulo m (i.e. basis of
the reduction as a module over ℤ/mℤ). -/
structure IsModBasis (m : ℕ) (v : ι → A) : Prop where
  span (G : AddSubgroup A) (top : ∀ x, m • x ∈ G) (gen : ∀ i, v i ∈ G) : ∀ x, x ∈ G
  indep (s : Finset ι) (a : ι → ℤ) (x : A) :
    (∑ i ∈ s, a i • v i) = m • x → ∀ i ∈ s, (m : ℤ) ∣ a i

universe u

lemma exists_modBasis (p : ℕ) [Fact p.Prime] (M : Type u) [AddCommGroup M] :
    ∃ (I : Type u) (v : I → M), IsModBasis p v := by
  suffices aux : ∀ (N : Type u) [AddCommGroup N] [Module (ZMod p) N]
      (π : M →+ N), Surjective π →
      (∀ x : M, π x = 0 ↔ ∃ y, p • y = x) →
      ∃ (I : Type u) (v : I → M), IsModBasis p v by
    let H := (p • AddMonoidHom.id M).range
    let := QuotientAddGroup.zmodModule (n := p) (H := H) (fun x => ⟨x,rfl⟩)
    exact aux _ (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H)
      (fun _ => QuotientAddGroup.eq_zero_iff _)
  intro N _ _ π surj ker
  let b := Module.Free.chooseBasis (ZMod p) N
  choose v hv using fun i => surj (b i)
  refine ⟨_,v,?_,?_⟩
  · intro G top gen x
    have hm : π x ∈ G.map π := by
      rw [← b.linearCombination_repr (π x), linearCombination_apply]
      refine sum_mem fun i _ => ?_
      exact ZMod.smul_mem (show b i ∈ G.map π from ⟨_,gen i,hv i⟩) _
    obtain ⟨y,hy,e⟩ := hm
    obtain ⟨z,hz⟩ := (ker (x-y)).mp (by rw [map_sub,e,sub_self])
    rw [sub_eq_iff_eq_add.mp hz.symm]
    exact G.add_mem (top z) hy
  · intro s a x e i hi
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    refine linearIndependent_iff'.mp b.linearIndependent s (fun i => (a i : ZMod p)) ?_ i hi
    have h := (ker _).mpr ⟨x,e.symm⟩
    simpa only [map_sum,map_zsmul,hv,Int.cast_smul_eq_zsmul] using h

namespace IsModBasis
variable {v : ι → A}

lemma one (v : ι → A) : IsModBasis 1 v where
  span G top _ x := by simpa using top x
  indep := by simp

lemma mul (h : IsModBasis m v) (k : IsModBasis n v)
    (hi : Injective (fun x : A => m • x)) : IsModBasis (m*n) v where
  span G top gen := by
    have h' := k.span (G.comap (m • AddMonoidHom.id A))
      (fun x => show m • (n • x) ∈ G from mul_smul m n x ▸ top x)
      (fun i => show m • (v i) ∈ G from G.nsmul_mem (gen i) m)
    exact h.span G h' gen
  indep s a x e := by
    rw [mul_smul] at e
    choose! z hz using h.indep s a _ e
    have ez : ∑ i ∈ s, z i • v i = n • x := by
      apply hi
      beta_reduce
      rw [Finset.smul_sum, ← e]
      exact Finset.sum_congr rfl fun i h => by
        rw [hz i h, mul_smul, Nat.cast_smul_eq_nsmul]
    intro i hi
    obtain ⟨y,hy⟩ := k.indep s z x ez i hi
    exact ⟨y, by rw [hz i hi,hy,Nat.cast_mul,mul_assoc]⟩

lemma pow (h : IsModBasis m v) (hi : Injective (fun x : A => m • x)) (n : ℕ) :
    IsModBasis (m^n) v := by
  induction n with
  | zero => rw [pow_zero]; exact one _
  | succ _ ih => rw [pow_succ']; exact h.mul ih hi

lemma toSum (h : IsModBasis m v)
    (π : A →+ B) (hs : Surjective π)
    (hk : ∀ x, π x = 0 → ∃ y, m • y = x) (hb : ∀ x : B, m • x = 0) :
    IsSum (fun i => cycMap hb (π (v i))) := by
  refine IsSum.mk ?_ ?_
  · let f := liftAddHom (fun i => cycMap hb (π (v i)))
    have hg := h.span (f.range.comap π) (fun x => by
      change π _ ∈ f.range
      rw [map_nsmul,hb]; exact f.range.zero_mem)
      (fun i => ⟨single i 1, (liftAddHom_apply_single ..).trans (cycMap_one ..)⟩)
    intro x
    obtain ⟨y,rfl⟩ := hs x
    obtain ⟨a,e⟩ := hg y
    exact ⟨a.support,a,e.symm⟩
  · intro s a e i hi
    let z (i) : ℤ := (a i).cast
    obtain ⟨y,hy⟩ := hk (∑ i ∈ s, z i • v i) (by
      rw [map_sum, ← e]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_zsmul, ← cycMap_int hb]
        unfold z
        rw [ZMod.intCast_zmod_cast])
    rw [← ZMod.intCast_zmod_cast (a i)]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (h.indep s z y hy.symm i hi)

open scoped TensorProduct
variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] [Module R A]

/-- The summands span, so any quotient exhibiting them as a direct
sum is automatically an isomorphism. -/
lemma tensor_bijective (h : IsModBasis m v) (he : ∀ x : E, m • x = 0)
    (F : A ⊗[R] E →+ B) (f : ι → E →+ B) (hf : IsSum f)
    (e : ∀ i x, F (v i ⊗ₜ[R] x) = f i x) :
    Bijective F := by
  let s (i : ι) : E →+ A ⊗[R] E := (TensorProduct.mk R A E (v i)).toAddMonoidHom
  let g := hf.lift s
  constructor
  · suffices LeftInverse g F from this.injective
    intro x
    induction x with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul a x =>
      let t := ((TensorProduct.mk R A E).flip x).toAddMonoidHom
      let H := ((g.comp F).comp t - t).ker
      suffices a ∈ H from sub_eq_zero.mp this
      refine h.span H ?_ ?_ a
      · intro b
        change g (F ((m • b) ⊗ₜ[R] x)) - (m • b) ⊗ₜ[R] x = 0
        rw [← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, he]
        simp
      · intro i
        change g (F (v i ⊗ₜ[R] x)) - _ = 0
        rw [e]
        exact sub_eq_zero.mpr (hf.lift_apply s i x)
  · intro y
    obtain ⟨r,a,rfl⟩ := hf.span y
    exact ⟨∑ i ∈ r, v i ⊗ₜ[R] a i, by simp [e]⟩

end IsModBasis

/-! ## Filtered-colimit presentation of direct sums

Use as finite stages the whole space with projector transitions.
Thus for instance if a family of sheaf maps from F to G exhibits
a direct sum stalkwise, we can apply cohomological compactness
using only endomorphisms of G.
-/

abbrev SumIx (ι : Type*) := Finset ι × ℕ

namespace IsSum
variable {f : ι → A →+ B}

/-- Criterion after applying an additive functor with continuity. -/
lemma of_part (g : ι → B →+ A)
    (self : ∀ i, (g i).comp (f i) = .id _)
    (other : ∀ i j, i ≠ j → (g i).comp (f j) = 0)
    (P : SumIx ι → B →+ B) (surj : ∀ x, ∃ r y, P r y = x)
    (eqn : ∀ r, P r = ∑ i ∈ r.1, (f i).comp (g i)) :
    IsSum f := by
  refine mk ?_ (indep_of_split g
    (fun i => DFunLike.congr_fun (self i))
    (fun i j ne => DFunLike.congr_fun (other i j ne)))
  intro x
  obtain ⟨r,y,rfl⟩ := surj x
  rw [eqn, AddMonoidHom.finsetSum_apply]
  exact ⟨r.1, fun i => g i y, rfl⟩

def part (h : IsSum f) (r : SumIx ι) : B →+ B :=
  ∑ i ∈ r.1, (f i).comp (h.proj i)

lemma part_apply (h : IsSum f) (r : SumIx ι) (x) :
    h.part r x = ∑ i ∈ r.1, f i (h.proj i x) := by
  rw [part, AddMonoidHom.finsetSum_apply]; rfl

lemma part_mem (h : IsSum f) (r : SumIx ι) {i} (hi : i ∈ r.1) (x) :
    h.part r (f i x) = f i x := by
  rw [part_apply, Finset.sum_eq_single_of_mem i hi
    (fun j _ ne => by rw [h.proj_other ne, map_zero]), h.proj_self]

lemma part_stable (h : IsSum f) {r s : SumIx ι} (e : r ≤ s) (x) :
    h.part s (h.part r x) = h.part r x := by
  rw [part_apply h r, map_sum]
  exact Finset.sum_congr rfl fun _ hi => h.part_mem s (e.1 hi) _

open Classical in
def step (h : IsSum f) {r s : SumIx ι} (_ : r ≤ s) : B →+ B :=
  if r = s then .id _ else h.part r

lemma isLimit (h : IsSum f) :
    IsDirectLimit.Add (A := fun _ => B) (fun _ _ => h.step) h.part := by
  constructor
  · simp [step]
  · intro i j k e e' x
    rcases e.eq_or_lt with rfl|a
    · simp [step]
    rcases e'.eq_or_lt with rfl|b
    · simp [step]
    simpa [step,a.ne,b.ne,(a.trans b).ne] using (h.part_stable e x).symm
  · intro i j e x
    rcases e.eq_or_lt with rfl|a
    · simp [step]
    simpa [step,a.ne] using h.part_stable e x
  · intro x
    obtain ⟨s,e⟩ := h.expand x
    exact ⟨(s,0),x, (h.part_apply _ _).trans e.symm⟩
  · intro i _ _ e
    obtain ⟨j,hj⟩ := exists_gt i
    exact ⟨j,hj.le,by simpa [step,hj.ne] using e⟩

end IsSum

/-! ## The sheaf case. -/

variable {S : Site}

lemma isSum_descent {X : AbSh S} {Y : AbSh S} {Z : AbSh S}
    (f : ι → X.Hom Y) (h : ∀ p, IsSum (fun i => (f i).app p))
    (u : ∀ p, Y.stalk p →+ Z.stalk p)
    (hu : ∀ i, X.sheets.Map Z.sheets (fun p x => u p ((f i).app p x))) :
    Y.sheets.Map Z.sheets (fun p => u p) := by
  rw [Sheets.map_iff_coact]
  intro p x
  change Z.sheets.coactAddHom p (u p x) = Site.G.mapAddHom u (Y.sheets.coactAddHom p x)
  obtain ⟨s,a,rfl⟩ := (h p).span x
  rw [map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Sheets.coactAddHom_apply, Site.G.mapAddHom_apply]
  rw [(f i).map.coact, Site.G.map_map]
  exact (hu i).coact _ _

variable {F : CxSh S} {G : CxSh S}

def ShSum (f : ι → F.Hom G) : Prop :=
  ∀ p n, IsSum (fun i => ((f i).app p).f n)

namespace ShSum

variable {f : ι → F.Hom G}

def proj (h : ShSum f) (i : ι) : G.Hom F where
  app p := {
    f n := (h p n).proj i
    comm {a b} e x :=
      ((h p a).square_proj (h p b) _ _ (fun j => ((f j).app p).comm e) i x).symm
  }
  map n := by
    refine isSum_descent (Z := F.term n) (fun j => (f j).term n) (fun p => h p n)
      (fun p => (h p n).proj i) ?_
    intro j U s hs
    by_cases e : i = j
    · subst j
      exact hs.congr fun p x => ((h p n).proj_self _ _).symm
    · exact ((F.sheets n).good_zero U).congr fun p x => ((h p n).proj_other e _).symm

lemma proj_self (h : ShSum f) (i) : (h.proj i).comp (f i) = .id _ := by
  ext p n x
  exact (h p n).proj_self _ _

lemma proj_other (h : ShSum f) {i j} (e : i ≠ j) :
    (h.proj i).comp (f j) = 0 := by
  ext p n x
  exact (h p n).proj_other e _

def part (h : ShSum f) (r : SumIx ι) : G.Hom G :=
  ∑ i ∈ r.1, (f i).comp (h.proj i)

lemma part_app (h : ShSum f) (r) (p n) :
    ((h.part r).app p).f n = (h p n).part r :=
  let φ : G.Hom G →+ _ :=
    { toFun := fun u => (u.app p).f n
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_sum φ _ _

open Classical in
def step (h : ShSum f) {r s : SumIx ι} (_ : r ≤ s) : G.Hom G :=
  if r = s then .id _ else h.part r

lemma step_app (h : ShSum f) {r s : SumIx ι} (e : r ≤ s) (p n) :
    ((h.step e).app p).f n = (h p n).step e := by
  unfold step IsSum.step
  split
  · rfl
  · exact part_app ..

lemma isEColim (h : ShSum f) (p) :
    Cx.IsEColim (X := fun _ => G.stalk p)
      (fun _ _ e => (h.step e).app p) (fun r => (h.part r).app p) := by
  intro n
  simp only [step_app, part_app]
  exact (h p n).isLimit

lemma step_refl (h : ShSum f) (r) : h.step (le_refl r) = .id _ := by simp [step]

lemma step_trans (h : ShSum f) {r s t : SumIx ι} (a : r ≤ s) (b : s ≤ t) :
    h.step (a.trans b) = (h.step b).comp (h.step a) := by
  refine CxSh.Hom.ext fun p => (h.isEColim p).step_trans a b

lemma comm (h : ShSum f) {r s : SumIx ι} (a : r ≤ s) :
    (h.part s).comp (h.step a) = h.part r := by
  refine CxSh.Hom.ext fun p => (h.isEColim p).comm a

end ShSum

end OAI.NumberTheory.Transcendence.Deep
