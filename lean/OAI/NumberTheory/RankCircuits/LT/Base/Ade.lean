module
public import OAI.NumberTheory.RankCircuits.LT.Base.Integral
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

open scoped RestrictedProduct

private abbrev package (K : Type) [Field K] [NumberField K] :=
  Πʳ r : Row, [B K r, B.int K r]

def Ade (K : Type) [Field K] [NumberField K] : Type := package K

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}

namespace Ade

def ap (x : Ade K) : ∀ r, B K r := x.1

instance : CoeFun (Ade K) (fun _ => ∀ r, B K r) := ⟨ap⟩

@[ext] lemma ext {x y : Ade K} (h : ∀ r, x r = y r) : x = y := Subtype.ext (funext h)
lemma late (x : Ade K) : ∀ᶠ r in cofinite, x r ∈ B.int K r := x.2

def mk (x : ∀ r, B K r) (h : ∀ᶠ r in cofinite, x r ∈ B.int K r) : Ade K := ⟨x,h⟩

@[simp] lemma mk_apply (x : ∀ r, B K r) (h) (r) : mk x h r = x r := by rfl

@[no_expose] instance : CommRing (Ade K) := inferInstanceAs (CommRing (package K))
@[no_expose] instance : TopologicalSpace (Ade K) := inferInstanceAs (TopologicalSpace (package K))

private local instance op : Fact (∀ r, IsOpen (B.int K r : Set (B K r))) :=
  ⟨fun _ => B.int_open⟩

instance : IsTopologicalRing (Ade K) := by
  change IsTopologicalRing (package K); infer_instance
instance : T2Space (Ade K) := by
  change T2Space (package K); infer_instance

section
variable (x y : Ade K) (r : Row)

@[simp] lemma zero_apply : (0:Ade K) r = 0 := by rfl
@[simp] lemma one_apply : (1:Ade K) r = 1 := by rfl
@[simp] lemma add_apply : (x+y) r = x r + y r := by rfl
@[simp] lemma sub_apply : (x-y) r = x r - y r := by rfl
@[simp] lemma neg_apply : (-x) r = -x r := by rfl
@[simp] lemma mul_apply : (x*y) r = x r * y r := by rfl

@[expose] def get : Ade K →+* B K r where
  toFun x := x r
  map_zero' := zero_apply r
  map_one' := one_apply r
  map_add' _ _ := add_apply ..
  map_mul' _ _ := mul_apply ..

@[simp] lemma get_apply : get r x = x r := rfl

@[simp] lemma natCast_apply (n : ℕ) : (n : Ade K) r = n := map_natCast (get r) n
@[simp] lemma intCast_apply (n : ℤ) : (n : Ade K) r = n := map_intCast (get r) n
@[simp] lemma ofNat_apply (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Ade K) r = ofNat(n) :=
  natCast_apply r n
@[simp] lemma pow_apply (n : ℕ) : (x^n) r = (x r)^n := map_pow (get r) _ _

@[fun_prop] lemma continuous_ap : Continuous (fun x : Ade K => x r) :=
  RestrictedProduct.continuous_eval _

@[fun_prop] lemma continuous_get : Continuous (get r (K:=K)) := continuous_ap r

end

instance : Nontrivial (Ade K) := (get none).domain_nontrivial
instance : CharZero (Ade K) := (get none).charZero

lemma tail_open (S : Set Row) :
    IsOpen {x : Ade K | ∀ r ∈ S, x r ∈ B.int K r} :=
  RestrictedProduct.isOpen_forall_imp_mem (fun _ => B.int_open)

lemma tendsto {ι : Type*} {l : Filter ι} {x : Ade K} {f : ι → Ade K} :
    Tendsto f l (𝓝 x) ↔
      (∀ r, Tendsto (fun i => f i r) l (𝓝 (x r))) ∧
      ∀ᶠ ir in l ×ˢ cofinite, f ir.1 ir.2 ∈ B.int K ir.2 := by
  let C := {r | x r ∈ B.int K r}
  have hC : C ∈ cofinite := x.late
  constructor
  · intro h
    exact ⟨fun r => ((continuous_ap r).tendsto x).comp h, mem_prod_iff.mpr
      ⟨_, h ((tail_open C).mem_nhds (fun _ => id)), C, hC, fun ir hir => hir.1 _ hir.2⟩⟩
  rintro ⟨h,hf⟩
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp hf
  let X := Πʳ r : Row, [B K r, B.int K r]_[𝓟 (C ∩ t)]
  let y : X := ⟨x.ap, eventually_principal.mpr (fun _ h => h.1)⟩
  let F (i : ι) : X := if hi : i ∈ s then
    ⟨(f i).ap, eventually_principal.mpr (fun r hr => hst (a:=(i,r)) ⟨hi,hr.2⟩)⟩ else y
  have h' : Tendsto F l (𝓝 y) := by
    rw [RestrictedProduct.isEmbedding_coe_of_principal.tendsto_nhds_iff, tendsto_pi_nhds]
    intro r
    refine (h r).congr' (eventually_mem_set.mpr hs |>.mono fun i hi => ?_)
    simp [F, hi]
  refine (((RestrictedProduct.continuous_inclusion
    (le_principal_iff.mpr (inter_mem hC ht))).tendsto y).comp h').congr' ?_
  filter_upwards [hs] with i hi
  rw [Function.comp_apply, show F i = _ from dite_eq_left hi]
  rfl

lemma compact_box (s : ∀ r, Set (B K r)) (hs : ∀ r, IsCompact (s r))
    (he : ∀ᶠ r in cofinite, ∀ x ∈ s r, x ∈ B.int K r) :
    IsCompact {x : Ade K | ∀ r, x r ∈ s r} := by
  have hh (r) : CompactSpace (s r) := isCompact_iff_compactSpace.mp (hs r)
  let f (z : ∀ r, s r) : Ade K :=
    mk (fun r => z r) (he.mono fun r h => h _ (z r).property)
  have hf : Continuous f :=
    continuous_iff_continuousAt.mpr fun _ => tendsto.mpr
      ⟨fun r => (continuous_subtype_val.comp (continuous_apply r)).tendsto _,
        (tendsto_snd.eventually he).mono fun qr h => h _ (qr.1 qr.2).property⟩
  convert! isCompact_range hf
  ext x
  exact ⟨fun h => ⟨fun r => ⟨_, h r⟩, rfl⟩, by rintro ⟨z,rfl⟩; exact fun r => (z r).property⟩

lemma _root_.OAI.NumberTheory.RankCircuits.LT.eventually_all_cofinite
    {X I : Type*} {l : Filter X} {P : X → I → Prop}
    (h : ∀ i, ∀ᶠ x in l, P x i)
    (he : ∀ᶠ xi in l ×ˢ cofinite, P xi.1 xi.2) : ∀ᶠ x in l, ∀ i, P x i := by
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp he
  filter_upwards [hs, (eventually_all_finite (show tᶜ.Finite from ht)).mpr (fun i _ => h i)]
    with x hx hx' i
  by_cases hi : i ∈ t
  · exact hst (a:=(x,i)) ⟨hx,hi⟩
  exact hx' i hi

lemma open_box (s : ∀ r, Set (B K r)) (hs : ∀ r, IsOpen (s r))
    (he : ∀ᶠ r in cofinite, ∀ x ∈ B.int K r, x ∈ s r) :
    IsOpen {x : Ade K | ∀ r, x r ∈ s r} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨h,hf⟩ := tendsto.mp (tendsto_id (α:=Ade K) (x:=𝓝 x))
  exact eventually_all_cofinite (l:=𝓝 x) (P:=fun x r => x r ∈ s r)
    (fun r => h r ((hs r).mem_nhds (hx r)))
    ((hf.and (tendsto_snd.eventually he)).mono fun _ h => h.2 _ h.1)

instance : WeaklyLocallyCompactSpace (Ade K) :=
  RestrictedProduct.weaklyLocallyCompactSpace_of_cofinite (fun _ => B.int_open)
    (cofinite_row.mpr (Eventually.of_forall fun _ => B.int_compact))

instance : LocallyCompactSpace (Ade K) := by infer_instance

open TopologicalSpace

lemma tail_embedding {s : Set (Ade K)} (h : ∀ᶠ r in cofinite, ∀ x ∈ s, x r ∈ B.int K r) :
    IsEmbedding (fun x : s => x.val.ap) := by
  refine ⟨isInducing_iff_nhds.mpr (fun x => ?_), fun _ _ h => Subtype.ext (ext (congrFun h))⟩
  refine le_antisymm (map_le_iff_le_comap.mp ?_) ?_
  · exact tendsto_pi_nhds.mpr fun r => ((continuous_ap r).comp continuous_subtype_val).tendsto x
  · rw [← tendsto_id', tendsto_subtype_rng]
    exact tendsto.mpr ⟨tendsto_pi_nhds.mp tendsto_comap,
      (tendsto_snd.eventually h).mono fun xr h => h _ xr.1.property⟩

instance : SecondCountableTopology (Ade K) := by
  let U (s : Finset Row) := {x : Ade K | ∀ r ∈ (s : Set Row)ᶜ, x r ∈ B.int K r}
  have h (s : Finset Row) : SecondCountableTopology (U s) :=
    (tail_embedding (s:=U s) ((eventually_mem_set.mpr (show (s : Set Row)ᶜ ∈ cofinite by simp)).mono
      (fun _ hr _ hx => hx _ hr))).secondCountableTopology
  refine secondCountableTopology_of_countable_cover (U:=U) (fun s => tail_open _) ?_
  refine Set.eq_univ_of_forall fun x => ?_
  have h := eventually_cofinite.mp x.late
  exact Set.mem_iUnion.mpr ⟨h.toFinset, fun r hr => by simpa using hr⟩

instance : MeasurableSpace (Ade K) := borel _
instance : BorelSpace (Ade K) := ⟨rfl⟩

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Ade K) (r : Row) :
    (∑ i ∈ s, f i) r = ∑ i ∈ s, f i r := map_sum (get r) _ _
@[simp] lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → Ade K) (r : Row) :
    (∏ i ∈ s, f i) r = ∏ i ∈ s, f i r := map_prod (get r) _ _

def diag : K →+* Ade K where
  toFun x := mk (fun r => B.diag r x) (B.diag_late x)
  map_zero' := by ext r : 1; simp
  map_one' := by ext r : 1; simp
  map_add' _ _ := by ext r : 1; simp
  map_mul' _ _ := by ext r : 1; simp

@[simp] lemma diag_apply (x : K) (r : Row) : diag x r = B.diag r x := by rfl

variable (f : K →+* L)

def map : Ade K →+* Ade L where
  toFun x := mk (fun r => B.map r f (x r)) (x.late.mono fun r => (B.map_int f).mpr)
  map_zero' := by ext r : 1; simp
  map_one' := by ext r : 1; simp
  map_add' _ _ := by ext r : 1; simp
  map_mul' _ _ := by ext r : 1; simp

@[simp] lemma map_apply (x : Ade K) (r : Row) : map f x r = B.map r f (x r) := by rfl
@[simp] lemma map_diag (x : K) : map f (diag x) = diag (f x) := ext (by simp)

lemma embedding_map : IsEmbedding (map f) := by
  constructor
  · refine isInducing_iff_nhds.mpr fun x => le_antisymm (map_le_iff_le_comap.mp ?_) ?_
    · obtain ⟨h,h'⟩ := tendsto.mp (tendsto_id (x:=𝓝 x))
      exact tendsto.mpr ⟨fun r => ((B.continuous_map r f).tendsto _).comp (h _),
        h'.mono fun _ => (B.map_int f).mpr⟩
    · obtain ⟨h,h'⟩ := tendsto.mp (show Tendsto (map f) _ (𝓝 (map f x)) from tendsto_comap)
      rw [← tendsto_id']
      exact tendsto.mpr ⟨fun r => (B.map_isometry r f).isEmbedding.tendsto_nhds_iff.mpr (h r),
        h'.mono fun _ => (B.map_int f).mp⟩
  · exact fun x y h => ext fun r => (B.map_isometry r f).injective (congrArg (·.ap r) h)

@[fun_prop] lemma continuous_map : Continuous (map f) := (embedding_map f).continuous
