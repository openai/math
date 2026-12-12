module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmTest
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GRestricted
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSmooth

/-!
# Products of tests

The product matrix uses a deterministic numbering of the basis depending
only on the local ranks, compatible literally with base change of the
coefficient ring. We also give more flexible `box_ρ_congr` (the two local
ranks need only be propositionally equal) and `box_ρ_single`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

namespace Test

open Function Filter
open scoped Matrix

section

variable {ι R : Type*} {J : ι → Type*}

private lemma bbRestrict (s : Set ι) (h : ∀ i ∉ s, Nonempty (Unique (J i))) :
    ∃ e : (∀ i, J i) ≃ (∀ i : s, J i), ∀ u i, e u i = u i := by
  classical
  let : ∀ i : {i // i ∉ s}, Unique (J i) := fun i => (h i i.2).some
  exact ⟨(Equiv.piEquivPiSubtypeProd (· ∈ s) J).trans (Equiv.prodUnique ..), fun _ _ => rfl⟩

lemma finiteTup [∀ i, Finite (J i)] (h : ∀ᶠ i in cofinite, Nonempty (Unique (J i))) :
    Finite (∀ i, J i) := by
  obtain ⟨s, hf, hs⟩ := hasBasis_cofinite.eventually_iff.mp h
  have := hf.fintype
  exact Finite.of_equiv _ (bbRestrict s (@hs)).choose.symm

lemma finprod_sum [∀ i, Fintype (J i)] [CommSemiring R]
    (f : ∀ i, J i → R) [Fintype (∀ i, J i)]
    (h : ∀ᶠ i in cofinite, Nonempty (Unique (J i)) ∧ ∀ j, f i j = 1) :
    (∏ᶠ i, ∑ j, f i j) = ∑ u : ∀ i, J i, ∏ᶠ i, f i (u i) := by
  classical
  obtain ⟨s, hf, hs⟩ := hasBasis_cofinite.eventually_iff.mp h
  let := hf.fintype
  obtain ⟨e, he⟩ := bbRestrict s fun i hi => (hs hi).1
  have prod (g : ι → R) (hg : ∀ i ∉ s, g i = 1) :
      (∏ᶠ i, g i) = ∏ i : s, g i := by
    rw [← finprod_eq_prod_of_fintype, finprod_set_coe_eq_finprod_mem, finprod_mem_def]
    exact finprod_congr fun i => by
      by_cases hi : i ∈ s <;> simp [hi, hg]
  rw [prod, Fintype.prod_sum, ← e.sum_comp]
  · refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [he]
    exact (prod _ fun _ hi => (hs hi).2 _).symm
  · intro i hi
    obtain ⟨⟨_⟩, h1⟩ := hs hi
    simp [h1]

variable (n : ι → ℕ) (hn : ∀ᶠ i in cofinite, n i = 1)

lemma std_unique (r : ℕ) (h : r = 1) : Nonempty (Unique (Fin r)) := by
  rw [h]
  exact ⟨inferInstance⟩

def tupleEquiv : Fin (∏ᶠ i, n i) ≃ ∀ i, Fin (n i) := by
  haveI := finiteTup (hn.mono fun i hi => std_unique _ hi)
  letI := Fintype.ofFinite (∀ i, Fin (n i))
  exact (Fintype.equivFinOfCardEq (by
    simpa using (finprod_sum (fun i (_ : Fin (n i)) => (1 : ℕ))
      (hn.mono fun i hi => ⟨std_unique _ hi, fun _ => rfl⟩)).symm)).symm

theorem tupleEquiv_cast (m : ι → ℕ) (hm : ∀ᶠ i in cofinite, m i = 1) (h : ∀ i, n i = m i)
    (k) (i : ι) :
    tupleEquiv m hm (Fin.cast (finprod_congr h) k) i = Fin.cast (h i) (tupleEquiv n hn k i) := by
  cases funext h
  rfl

end

/-! ### Product matrices -/

namespace ProductMatrix

variable {ι R : Type*} [CommSemiring R]
variable {n m l : ι → ℕ}
local notation "Std₁ " n:arg => ∀ᶠ i in cofinite, n i = 1
variable (hn : Std₁ n) (hm : Std₁ m) (hl : Std₁ l)

abbrev Family (n m : ι → ℕ) (R : Type*) :=
  ∀ i, Matrix (Fin (n i)) (Fin (m i)) R

def Good (A : Family n m R) : Prop := ∀ᶠ i in cofinite, ∀ x y, A i x y = 1

lemma Good.finite {A : Family n m R} (h : Good A) (x : ∀ i, Fin (n i)) (y : ∀ i, Fin (m i)) :
    HasFiniteMulSupport (fun i => A i (x i) (y i)) :=
  eventually_cofinite.mp (show ∀ᶠ i in cofinite, A i (x i) (y i) = 1 from
    Eventually.mono h fun _ hi => hi _ _)

include hn hm in
def mat (A : Family n m R) :
    Matrix (Fin (∏ᶠ i, n i)) (Fin (∏ᶠ i, m i)) R :=
  Matrix.of fun x y => ∏ᶠ i, A i (tupleEquiv n hn x i) (tupleEquiv m hm y i)

lemma good_diag (A : Family n n R) (ha : ∀ᶠ i in cofinite, A i = 1)
    (h : Std₁ n) :
    Good A := by
  unfold Good
  filter_upwards [ha, h] with i hi hn x y
  obtain ⟨_⟩ := std_unique _ hn
  rw [hi, Subsingleton.elim x y, Matrix.one_apply_eq]

lemma mat_mul {A : Family n m R} {B : Family m l R} (ha : Good A) (hb : Good B) :
    mat hn hl (fun i => A i * B i) = mat hn hm A * mat hm hl B := by
  let := Fintype.ofEquiv _ (tupleEquiv m hm)
  ext x y
  simp only [Matrix.mul_apply, mat, Matrix.of_apply]
  rw [finprod_sum, ← (tupleEquiv m hm).sum_comp]
  · exact Finset.sum_congr rfl fun z _ =>
      finprod_mul_distrib (ha.finite ..) (hb.finite ..)
  · unfold Good at ha hb
    filter_upwards [hm, ha, hb] with i hi h1 h2
    exact ⟨std_unique _ hi, fun j => by rw [h1, h2, mul_one]⟩

lemma mat_one : mat hn hn (R := R) (fun _ => 1) = 1 := by
  ext x y
  rw [Matrix.one_apply, mat, Matrix.of_apply]
  split_ifs with e
  · subst y
    exact (finprod_congr fun _ => Matrix.one_apply_eq ..).trans finprod_one
  · have h := (tupleEquiv _ hn).injective.ne e
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact finprod_eq_zero _ i (Matrix.one_apply_ne hi)
      ((good_diag _ (.of_forall fun _ => rfl) hn).finite ..)

end ProductMatrix

/-! ### Almost everywhere trivial -/

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {R S : Type} [CommRing R] [CommRing S]
  (K : ∀ i, Subgroup (G i)) (T : ∀ i, Test R (G i))

def Standard : Prop :=
  ∀ᶠ i in cofinite, (T i).H = K i ∧ (T i).n = 1 ∧ ∀ g, (T i).ρ g = 1

variable {K T}

theorem Standard.H (h : Standard K T) :
    ∀ᶠ i in cofinite, (T i).H = K i :=
  Eventually.mono h fun _ hi => hi.1

theorem Standard.n (h : Standard K T) :
    ∀ᶠ i in cofinite, (T i).n = 1 :=
  Eventually.mono h fun _ hi => hi.2.1

theorem Standard.ρ (h : Standard K T) :
    ∀ᶠ i in cofinite, ∀ g, (T i).ρ g = 1 :=
  Eventually.mono h fun _ hi => hi.2.2

theorem standard_iff (hK : ∀ i, (K i).IsCO) :
    Standard K T ↔ ∀ᶠ i in cofinite, T i = triv R (hK i) := by
  unfold Standard
  refine eventually_congr (.of_forall fun i => ⟨fun h => ext h.1 h.2.1 ?_, fun h => ?_⟩)
  · intro g hg x y
    obtain ⟨_⟩ := std_unique _ h.2.1
    rw [h.2.2, triv_ρ, Subsingleton.elim x y, Matrix.one_apply_eq, Matrix.one_apply_eq]
  · rw [h]
    exact ⟨rfl, rfl, triv_ρ _⟩

theorem Standard.ker (h : Standard K T) :
    ∀ᶠ i in cofinite, (T i).ker = K i :=
  Eventually.mono h fun i hi => by
    rw [← hi.1]
    exact le_antisymm (T i).ker_le fun _ hx => (T i).mem_ker.mpr ⟨hx, hi.2.2 _⟩

theorem Standard.map (h : Standard K T) (f : R →+* S) :
    Standard K (fun i => (T i).map f) :=
  Eventually.mono h fun _ hi => ⟨hi.1, hi.2.1, fun _ => by
    rw [map_ρ, hi.2.2, Matrix.map_one _ f.map_zero f.map_one]⟩

theorem standard_map_iff {f : R →+* S} (hf : Injective f) :
    Standard K (fun i => (T i).map f) ↔ Standard K T :=
  ⟨fun h => Eventually.mono h fun _ hi =>
    ⟨hi.1, hi.2.1, fun g => Matrix.map_injective hf ((hi.2.2 g).trans
      (Matrix.map_one _ f.map_zero f.map_one).symm)⟩, fun h => h.map f⟩

/-! ### Product test -/

open ProductMatrix

variable (K T) (h : Standard K T)

namespace Box

abbrev group := Modularity.R.box K (fun i => (T i).H)

def component (g : group K T) (i) : (T i).H :=
  ⟨g.val i, (Modularity.R.mem_box ..).mp g.2 i⟩

def matrices (g : group K T) : Family (fun i => (T i).n) (fun i => (T i).n) R :=
  fun i => (T i).ρ (component K T g i)

include h

lemma good (g : group K T) : Good (matrices K T g) :=
  good_diag _ (h.ρ.mono fun _ hi => hi _) h.n

lemma lc : IsLocallyConstant (matrices K T) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨s, hf, hs⟩ := hasBasis_cofinite.eventually_iff.mp h.ρ
  have ev : ∀ᶠ y in nhds x, ∀ i ∈ s, matrices K T y i = matrices K T x i :=
    (eventually_all_finite hf).mpr fun i _ => by
      have hc : Continuous (fun g => component K T g i) :=
        ((RestrictedProduct.continuous_eval i).comp continuous_subtype_val).subtype_mk _
      exact (IsLocallyConstant.iff_eventually_eq _).mp ((T i).lc.comp_continuous hc) x
  filter_upwards [ev] with y hy
  funext i
  by_cases hi : i ∈ s
  · exact hy i hi
  · exact (hs hi _).trans (hs hi _).symm

def ρ : group K T →* Matrix (Fin (∏ᶠ i, (T i).n)) (Fin (∏ᶠ i, (T i).n)) R where
  toFun g := mat h.n h.n (matrices K T g)
  map_one' := (congrArg _ (show matrices K T 1 = (fun _ => 1) from
    funext fun i => map_one (T i).ρ)).trans (mat_one _)
  map_mul' g g' := by
    rw [← mat_mul _ _ _ (good K T h g) (good K T h g')]
    exact congrArg _ (funext fun i =>
      map_mul (T i).ρ (component K T g i) (component K T g' i))

end Box

variable [Fact (∀ i, IsOpen (K i : Set (G i)))]

open Modularity.R (RP single single_same single_ne)

/-- Tensor product of a standard family of tests. -/
def box : Test R (RP K) where
  H := Box.group K T
  co := Modularity.R.box_co K _ h.H (fun i => (T i).co)
  n := ∏ᶠ i, (T i).n
  ρ := Box.ρ K T h
  lc := (Box.lc K T h).comp (mat h.n h.n)

theorem box_H : (box K T h).H = Modularity.R.box K (fun i => (T i).H) := rfl

theorem box_n : (box K T h).n = ∏ᶠ i, (T i).n := rfl

variable {K T}

theorem mem_box_H {x} : x ∈ (box K T h).H ↔ ∀ i, x i ∈ (T i).H :=
  Modularity.R.mem_box ..

@[simp] theorem single_mem_box_H (i x) : single K i x ∈ (box K T h).H ↔ x ∈ (T i).H :=
  Modularity.R.single_mem_box ..

def boxIX : (box K T h).IX ≃ (∀ i, (T i).IX) := tupleEquiv _ h.n

theorem box_ρ (g) (x y) :
    (box K T h).ρ g x y =
      ∏ᶠ i, (T i).ρ ⟨g.val i, (mem_box_H h).mp g.2 i⟩ (boxIX h x i) (boxIX h y i) := rfl

variable {U : ∀ i, Test R (G i)} (h' : Standard K U)

lemma box_n_congr (hn : ∀ i, (T i).n = (U i).n) :
    (box K T h).n = (box K U h').n := finprod_congr hn

lemma boxIX_cast (hn : ∀ i, (T i).n = (U i).n) (x) (i) :
    boxIX h' (Fin.cast (box_n_congr h h' hn) x) i = Fin.cast (hn i) (boxIX h x i) :=
  tupleEquiv_cast _ h.n _ h'.n hn x i

lemma box_ρ_congr (hn : ∀ i, (T i).n = (U i).n)
    {g : (box K T h).H} {g' : (box K U h').H}
    (hr : ∀ i a b,
      (T i).ρ ⟨g.val i, (mem_box_H h).mp g.2 i⟩ a b =
      (U i).ρ ⟨g'.val i, (mem_box_H h').mp g'.2 i⟩
        (Fin.cast (hn i) a) (Fin.cast (hn i) b))
    (x y) :
    (box K T h).ρ g x y = (box K U h').ρ g'
      (Fin.cast (box_n_congr h h' hn) x) (Fin.cast (box_n_congr h h' hn) y) := by
  simp_rw [box_ρ, hr, boxIX_cast h h' hn]

lemma box_ρ_eq {g g' : (box K T h).H}
    (hr : ∀ i, (T i).ρ ⟨g.val i, (mem_box_H h).mp g.2 i⟩ =
      (T i).ρ ⟨g'.val i, (mem_box_H h).mp g'.2 i⟩) :
    (box K T h).ρ g = (box K T h).ρ g' :=
  Matrix.ext (box_ρ_congr h h (fun _ => rfl) (by intro i a b; rw [hr]; rfl))

lemma box_ρ_one {g : (box K T h).H}
    (hr : ∀ i, (T i).ρ ⟨g.val i, (mem_box_H h).mp g.2 i⟩ = 1) :
    (box K T h).ρ g = 1 :=
  (box_ρ_eq h (g' := 1) (fun i => (hr i).trans (map_one (T i).ρ).symm)).trans (map_one _)

lemma mem_box_ker {x : RP K} (hx : ∀ i, x i ∈ (T i).ker) : x ∈ (box K T h).ker :=
  (mem_ker _).mpr ⟨(mem_box_H h).mpr (fun i => (T i).ker_le (hx i)),
    box_ρ_one h fun i => ((T i).mem_ker.mp (hx i)).choose_spec⟩

lemma box_ker_le : Modularity.R.box K (fun i => (T i).ker) ≤ (box K T h).ker :=
  fun _ hx => mem_box_ker h ((Modularity.R.mem_box ..).mp hx)

lemma single_mem_box_ker {i} {x} (hx : x ∈ (T i).ker) : single K i x ∈ (box K T h).ker :=
  box_ker_le h ((Modularity.R.single_mem_box ..).mpr hx)

lemma map_box (f : R →+* S) :
    (box K T h).map f = box K (fun i => (T i).map f) (h.map f) := by
  refine ext rfl rfl ?_
  intro g hg x y
  rw [map_entry, box_ρ, box_ρ]
  exact f.toMonoidHom.map_finprod
    ((Box.good K T h ⟨g, hg⟩).finite (boxIX h x) (boxIX h y))

/-! ### At a single factor -/

open scoped Classical in
lemma box_ρ_single (i) (g : (T i).H) (x y) :
    (box K T h).ρ ⟨single K i g, (single_mem_box_H h ..).mpr g.2⟩ x y =
      if ∀ j, j ≠ i → boxIX h x j = boxIX h y j
      then (T i).ρ g (boxIX h x i) (boxIX h y i)
      else 0 := by
  let z : Box.group K T := ⟨_, (single_mem_box_H h ..).mpr g.2⟩
  have es : Box.matrices K T z i = (T i).ρ g :=
    congrArg (T i).ρ (Subtype.ext (single_same ..))
  have en j (hj : j ≠ i) : Box.matrices K T z j = 1 :=
    (congrArg (T j).ρ (show Box.component K T z j = 1 from
      Subtype.ext (single_ne _ hj _))).trans (map_one _)
  change (∏ᶠ j, Box.matrices K T z j (boxIX h x j) (boxIX h y j)) = _
  split_ifs with hr
  · rw [finprod_eq_single _ i, es]
    intro j hj
    rw [en j hj, hr j hj, Matrix.one_apply_eq]
  · push Not at hr
    obtain ⟨j, hj, ne⟩ := hr
    exact finprod_eq_zero _ j (by rw [en j hj, Matrix.one_apply_ne ne]) ((Box.good K T h z).finite ..)

lemma box_ρ_single_scalar (i) (g : (T i).H) (c : R)
    (hg : (T i).ρ g = c • (1 : Matrix (T i).IX (T i).IX R)) :
    (box K T h).ρ ⟨single K i g, (single_mem_box_H h ..).mpr g.2⟩ =
      c • (1 : Matrix (box K T h).IX (box K T h).IX R) := by
  ext x y
  rw [box_ρ_single, hg, Matrix.smul_apply, Matrix.smul_apply]
  split_ifs with e
  · by_cases d : boxIX h x i = boxIX h y i
    · have : x = y := (boxIX h).injective <| funext fun j => by
        rcases eq_or_ne j i with rfl|hj
        · exact d
        · exact e j hj
      rw [this, Matrix.one_apply_eq, Matrix.one_apply_eq]
    · have : x ≠ y := by rintro rfl; exact d rfl
      rw [Matrix.one_apply_ne d, Matrix.one_apply_ne this]
  · have : x ≠ y := by rintro rfl; exact e (fun _ _ => rfl)
    rw [Matrix.one_apply_ne this, smul_zero]

/-! ### Slicing
For smooth target a family of global columns transforms correctly iff every local slice
(transverse indices fixed) does.
-/

variable [DecidableEq ι]

lemma box_ρ_single_sum {M : Type*} [AddCommMonoid M] [Module R M]
    (i) (g : (T i).H) (f : (box K T h).IX → M) (u : ∀ i, (T i).IX) (b : (T i).IX) :
    ∑ x, (box K T h).ρ ⟨single K i g, (single_mem_box_H h ..).mpr g.2⟩
        x ((boxIX h).symm (update u i b)) • f x =
      ∑ a, (T i).ρ g a b • f ((boxIX h).symm (update u i a)) := by
  simp_rw [box_ρ_single, Equiv.apply_symm_apply, update_self]
  symm
  refine Fintype.sum_of_injective (fun a => (boxIX h).symm (update u i a)) ?_ _ _ ?_ ?_
  · intro a a' e
    simpa using congrFun ((boxIX h).symm.injective e) i
  · intro x hx
    rw [ite_eq_right, zero_smul]
    intro hr
    apply hx
    refine ⟨boxIX h x i, (boxIX h).symm_apply_eq.mpr (update_eq_iff.mpr ⟨rfl, ?_⟩)⟩
    intro j hj
    rw [hr j hj, Equiv.apply_symm_apply, update_of_ne hj]
  · intro a
    rw [Equiv.apply_symm_apply, update_self, ite_eq_left]
    intro j hj; simp [hj]

variable {π : Rep R (RP K)}

lemma slice_areColumns {x : (box K T h).IX → π}
    (hx : (box K T h).AreColumns π x) (i) (u : ∀ i, (T i).IX) :
    (T i).AreColumns (π.pull (single K i)) (fun a => x ((boxIX h).symm (update u i a))) :=
  fun g a => (hx _ _).trans (box_ρ_single_sum h i g x u a)

/-- Restrict a global test-intertwiner to a slice with transverse coordinates fixed. -/
def slice (f : (box K T h).Hom π) (i) (u : ∀ i, (T i).IX) :
    (T i).Hom (π.pull (single K i)) :=
  (T i).fromColumns (slice_areColumns h ((box K T h).ρ_column f) i u)

lemma column_slice (f : (box K T h).Hom π) (i u a) :
    (T i).column (slice h f i u) a =
      (box K T h).column f ((boxIX h).symm (update u i a)) :=
  (T i).column_fromColumns _ _

lemma box_areColumns [∀ i, IsTopologicalGroup (G i)] (hp : π.IsSmooth)
    {x : (box K T h).IX → π}
    (hx : ∀ i (u : ∀ i, (T i).IX), (T i).AreColumns (π.pull (single K i))
      (fun a => x ((boxIX h).symm (update u i a)))) :
    (box K T h).AreColumns π x := by
  let t := box K T h
  let f := t.lin π x
  let S : Set t.H := {g | ∀ v, f (t.rep.ρ g v) = π.ρ g (f v)}
  have hc : IsClosed S := by
    dsimp only [S]
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun v => ⟨?_⟩
    have lc : IsLocallyConstant (fun g : t.H => f (t.rep.ρ g v)) :=
      t.lc.comp (fun M => f (M *ᵥ v))
    exact (lc.prodMk ((hp.lc (f v)).comp_continuous continuous_subtype_val))
      {p | p.1 ≠ p.2}
  have hm (g g' : t.H) (hg : g ∈ S) (hg' : g' ∈ S) : g * g' ∈ S := by
    intro v
    rw [map_mul, Module.End.mul_apply, hg, hg', Subgroup.coe_mul, map_mul, Module.End.mul_apply]
  have hs (i) (g : (T i).H) :
      (⟨single K i g, (single_mem_box_H h ..).mpr g.2⟩ : t.H) ∈ S := by
    intro v
    refine LinearMap.congr_fun (t.lin_intertwines x _ ?_) v
    intro a
    obtain ⟨u, rfl⟩ := (boxIX h).symm.surjective a
    have hz := (hx i u g (u i)).trans (box_ρ_single_sum h i g x u (u i)).symm
    beta_reduce at hz
    rw [update_eq_self_iff.mpr rfl] at hz
    exact hz
  have hall (g : t.H) : g ∈ S := by
    suffices hh : g.val ∈ Subtype.val '' S from
      (Subtype.val_injective.mem_set_image).mp hh
    refine Modularity.R.single_closed_induction K g.val (· ∈ Subtype.val '' S)
      (t.co.isClosed.isClosedEmbedding_subtypeVal.isClosedMap S hc)
      ⟨1, fun v => by simp, rfl⟩ ?_
    rintro i _ ⟨z, hz, rfl⟩
    exact ⟨_, hm _ _ (hs i ⟨_, (mem_box_H h).mp g.2 i⟩) hz, rfl⟩
  refine (t.areColumns_iff x).mpr ⟨⟨f, fun g => LinearMap.ext (hall g)⟩, ?_⟩
  exact funext (t.lin_single x)

/-- The global eigen constraints arising from local ones: only singletons are tested. -/
def singleConstraints (K : ∀ i, Subgroup (G i)) (s : ∀ i, Set (G i × R)) :
    Set (RP K × R) :=
  ⋃ i, (fun z => (single K i z.1, z.2)) '' s i

lemma slice_eigen {f : (box K T h).Hom π} {s : ∀ i, Set (G i × R)}
    (hf : f ∈ (box K T h).Eigen π (singleConstraints K s)) (i u) :
    slice h f i u ∈ (T i).Eigen (π.pull (single K i)) (s i) := by
  rw [mem_Eigen_iff]
  intro z hz a
  rw [column_slice]
  exact hf _ (Set.mem_iUnion.mpr ⟨i, z, hz, rfl⟩) _

lemma box_eigen_iff (f : (box K T h).Hom π) (s : ∀ i, Set (G i × R)) :
    f ∈ (box K T h).Eigen π (singleConstraints K s) ↔
      ∀ i u, slice h f i u ∈ (T i).Eigen (π.pull (single K i)) (s i) := by
  refine ⟨slice_eigen h, fun hf => ((box K T h).mem_Eigen_iff ..).mpr ?_⟩
  intro w hw a
  obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hw
  obtain ⟨u, rfl⟩ := (boxIX h).symm.surjective a
  have hs := ((T i).mem_Eigen_iff ..).mp (hf i u) z hz (u i)
  rw [column_slice, update_eq_self_iff.mpr rfl] at hs
  exact hs

end Test
end OAI.NumberTheory.Transcendence.Modularity
