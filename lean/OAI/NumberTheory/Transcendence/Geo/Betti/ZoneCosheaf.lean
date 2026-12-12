module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneLocal
public import OAI.NumberTheory.Transcendence.Geo.Cx.FilteredColimit
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# MV and cosheaf induction for support zones

Computing cohomology with supports in opens (ambient space compact),
given local data on nicer subsets.
-/

@[expose] public section
noncomputable section

open Set Function

namespace OAI.NumberTheory.Transcendence.Betti.Zone

open Cx

variable {X : Type} {S T B : Set X}

lemma supp_mono (h : S ⊆ T) : supp S ≤ supp T :=
  rel_le_rel (compl_subset_compl.mpr h)

namespace Supp

variable [TopologicalSpace X]
  {A R : Type} [AddCommGroup A] [CommRing R] {i : ℤ}

abbrev L (A : Type) [AddCommGroup A] (S : Set X) (i : ℤ) := H A (supp S) i

def incl (h : S ⊆ T) : cx A (supp S) ⟶ₖ cx A (supp T) := relax (supp_mono h)

def send (h : S ⊆ T) : L R S i →ₗ[R] L R T i := relaxH (supp_mono h)

lemma inj (h : S ⊆ T) : Injective ((incl (A := A) h).f i) :=
  relax_inj _ subset_union_left

lemma incl_comp (h : S ⊆ T) (k : T ⊆ B) (x : (cx A (supp S)).E i) :
    (incl k).f i ((incl h).f i x) = (incl (h.trans k)).f i x :=
  congrArg (fun f => f.f i x) (relax_comp (supp_mono h) (supp_mono k))

lemma incl_elt (h : S ⊆ T) {a : (cochain A X).E i} (ha : Van (supp S).bd a) :
    (incl h).f i (elt _ _ ha) = elt _ _ (ha.mono (supp_mono h).2) :=
  relax_elt _ _

lemma send_comp (h : S ⊆ T) (k : T ⊆ B) (x : L R S i) :
    send k (send h x) = send (h.trans k) x :=
  relaxH_comp _ _ x

open TopologicalSpace

variable (A) in
lemma mv [MetrizableSpace X]
    (h : (IsOpen S ∧ IsOpen T) ∨ (IsClosed S ∧ IsClosed T)) :
    IsCart (incl (A := A) (inter_subset_left (s := S) (t := T))) (incl inter_subset_right)
      (incl (show S ⊆ S ∪ T from subset_union_left)) (incl subset_union_right) := by
  apply IsCart.of_shortExact
  refine { inj := fun i _ _ e => inj inter_subset_left (congrArg prod.fst e)
           exact := fun i z => ?_
           surj := fun i z => ?_ }
  · rw [MV.diff_f,sub_eq_zero]
    constructor
    · obtain ⟨a,ha,ea⟩ := elt_surj (prod.fst z)
      obtain ⟨b,hb,eb⟩ := elt_surj (prod.snd z)
      rw [← ea,← eb,incl_elt,incl_elt,elt_eq]
      intro e
      have van : Van (supp (S ∩ T)).bd a := by
        intro x hx
        by_cases hx' : x ∈ S
        · exact (e x trivial).trans (hb x (fun m => hx ⟨hx',m⟩))
        · exact ha x hx'
      refine ⟨elt _ _ van, prod.ext ?_ ?_⟩
      · exact (incl_elt inter_subset_left van).trans ea
      · exact (incl_elt inter_subset_right van).trans (((elt_eq _ hb).mpr e).trans eb)
    · rintro ⟨u,rfl⟩
      exact (incl_comp inter_subset_left subset_union_left u).trans (incl_comp inter_subset_right subset_union_right u).symm
  · obtain ⟨a,ha,rfl⟩ := elt_surj z
    have ha' : Van (Tᶜ ∩ Sᶜ) a := ha.mono fun _ hx hz => hz.elim hx.2 hx.1
    obtain ⟨b,hb,e⟩ := glue_zero (h.elim
      (fun ho => Or.inr ⟨ho.2.isClosed_compl,ho.1.isClosed_compl⟩)
      (fun hc => Or.inl ⟨hc.2.isOpen_compl,hc.1.isOpen_compl⟩)) ha'
    have hba : Van Tᶜ (b-a) := by
      intro x hx; rw [map_sub,e x hx,sub_self]
    refine ⟨prod.mk (elt _ _ hb) (elt _ _ hba),?_⟩
    rw [MV.diff_f]
    simp only [prod.fst_mk, prod.snd_mk]
    have el := incl_elt (T := S ∪ T) subset_union_left hb
    have er := incl_elt (T := S ∪ T) subset_union_right hba
    refine (congrArg₂ (fun x y => x - y) el er).trans ((sub_elt _ _).trans ?_)
    exact (elt_eq _ ha).mpr (fun x _ => congrArg ((germ x).f i) (sub_sub_cancel b a))

variable {ι : Type*} [Preorder ι] {G : ι → Set X}

variable (A) in
lemma colim [CompactSpace X] (m : Monotone G) (h : ∀ j, G j ⊆ S)
    (cover : ∀ K, IsCompact K → K ⊆ S → ∃ j, K ⊆ G j) :
    IsEColim (fun _ _ e => incl (A := A) (m e)) (fun j => incl (h j)) := by
  intro i
  refine {
    step_refl := ?_
    step_trans := fun e f x => (incl_comp (m e) (m f) x).symm
    comm := fun e x => incl_comp (m e) (h _) x
    eq := fun e => ⟨_,le_rfl,congrArg _ (inj _ e)⟩
    surj := ?_ }
  · intro j x
    simp only [incl,relax_id]; rfl
  · intro z
    obtain ⟨a,ha,rfl⟩ := elt_surj z
    obtain ⟨j,hj⟩ := cover _ (isOpen_germ_zero a).isClosed_compl.isCompact
      (fun _ hx => by_contra fun ht => hx (ha _ ht))
    have v : Van (supp (G j)).bd a := fun x hx => by_contra fun e => hx (hj e)
    exact ⟨j,elt _ _ v,incl_elt (h j) v⟩

lemma subsingleton_empty : Subsingleton (L A (∅ : Set X) i) := by
  have h := relax_zero (A := A) (supp_mono (Subset.rfl (s := (∅ : Set X))))
    (fun _ _ he => he)
  rw [relax_id] at h
  exact ⟨fun x y => by simpa [sub_eq_zero] using congrArg (fun f => f.H i (x-y)) h⟩

variable {U : Type} {j : U → X} {n : ℤ}

structure Seeds (R : Type) [CommRing R] (j : U → X) (n : ℤ) where
  point (x : U) : L R {j x} n

namespace Seeds

def gen (s : Seeds R j n) (x : U) (hx : j x ∈ S) : L R S n :=
  send (singleton_subset_iff.mpr hx) (s.point x)

lemma send_gen (s : Seeds R j n) (x : U) (hx : j x ∈ S) (h : S ⊆ T) :
    send h (s.gen x hx) = s.gen x (h hx) :=
  send_comp _ _ _

structure Good (s : Seeds R j n) (S : Set X) : Prop where
  high {i : ℤ} (hi : n < i) : Subsingleton (L R S i)
  span (M : Submodule R (L R S n)) : (∀ x hx, s.gen x hx ∈ M) → ∀ a, a ∈ M
  hasTrace : ∃ tr : L R S n →ₗ[R] R, ∀ x hx, tr (s.gen x hx) = 1

namespace Good
variable {s : Seeds R j n}

lemma empty : s.Good ∅ where
  high _ := subsingleton_empty
  span M _ a := (subsingleton_empty.allEq a 0).symm ▸ M.zero_mem
  hasTrace := ⟨0,fun _ hx => hx.elim⟩

def trace (h : s.Good S) : L R S n →ₗ[R] R := h.hasTrace.choose

lemma trace_gen (h : s.Good S) (x : U) (hx : j x ∈ S) :
    h.trace (s.gen x hx) = 1 :=
  h.hasTrace.choose_spec x hx

lemma trace_send (hT : s.Good T) (hS : s.Good S) (h : S ⊆ T) (a : L R S n) :
    hT.trace (send h a) = hS.trace a := by
  refine hS.span ((hT.trace ∘ₗ send h).eqLocus hS.trace) (fun x hx => ?_) a
  change hT.trace (send h _) = hS.trace _
  rw [send_gen,trace_gen,trace_gen]

lemma span_send (hS : s.Good S) {M : Submodule R (L R T n)}
    (hm : ∀ x hx, s.gen x hx ∈ M) (h : S ⊆ T) (a : L R S n) :
    send h a ∈ M :=
  hS.span (M.comap (send h)) (by simp only [Submodule.mem_comap,send_gen]; exact fun x _ => hm x _) a

private lemma lift_of_surj {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) (hf : Surjective f) (t : M →ₗ[R] R) (h : f.ker ≤ t.ker) :
    ∃ g : N →ₗ[R] R, ∀ x, g (f x) = t x := by
  refine ⟨f.ker.liftQ t h ∘ₗ (f.quotKerEquivOfSurjective hf).symm.toLinearMap,?_⟩
  simp

lemma union [MetrizableSpace X] (hS : s.Good S) (hT : s.Good T) (hI : s.Good (S ∩ T))
    (h : (IsOpen S ∧ IsOpen T) ∨ (IsClosed S ∧ IsClosed T)) :
    s.Good (S ∪ T) := by
  have m := mv R h
  have l : S ⊆ S ∪ T := subset_union_left
  have r : T ⊆ S ∪ T := subset_union_right
  have cover {i} (hi : n ≤ i) (z : L R (S ∪ T) i) :
      ∃ x y, send l x - send r y = z :=
    (m.right_exact rfl z).mp ((hI.high (by omega)).allEq ..)
  let f i : L R S i × L R T i →ₗ[R] L R (S ∪ T) i :=
    (send l).coprod (-send r)
  have surj {i} (hi : n ≤ i) : Surjective (f i) := by
    intro z; obtain ⟨x,y,rfl⟩ := cover hi z
    exact ⟨(x,y),(sub_eq_add_neg ..).symm⟩
  constructor
  · intro i hi
    have := hS.high hi
    have := hT.high hi
    exact (surj hi.le).subsingleton
  · intro M hm z
    obtain ⟨x,y,rfl⟩ := cover le_rfl z
    exact M.sub_mem (hS.span_send hm ..) (hT.span_send hm ..)
  · have ker : (f n).ker ≤ (hS.trace.coprod (-hT.trace)).ker := by
      rintro ⟨x,y⟩ (e : send l x + -send r y = 0)
      obtain ⟨z,rfl,rfl⟩ := (m.mid_exact x y).mp (sub_eq_zero.mp ((sub_eq_add_neg ..).trans e))
      change hS.trace (send inter_subset_left z) + -hT.trace (send inter_subset_right z) = 0
      rw [hS.trace_send hI,hT.trace_send hI,add_neg_cancel]
    obtain ⟨tr,e⟩ := lift_of_surj _ (surj le_rfl) _ ker
    refine ⟨tr, ?_⟩
    rintro x (hx | hx)
    · simpa [f,send_gen,trace_gen] using e (s.gen x hx,0)
    · simpa [f,send_gen,trace_gen] using e (0,-s.gen x hx)

lemma directed [CompactSpace X] [IsDirectedOrder ι]
    (m : Monotone G) (h : ∀ k, G k ⊆ S)
    (cover : ∀ K, IsCompact K → K ⊆ S → ∃ k, K ⊆ G k) (g : ∀ k, s.Good (G k)) :
    s.Good S := by
  have c := (colim R m h cover).isHColim
  constructor
  · intro i hi
    suffices ∀ x : L R S i, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
    intro x; obtain ⟨k,u,rfl⟩ := (c i).surj x
    rw [((g k).high hi).allEq u 0,map_zero]
  · intro M hm x
    obtain ⟨k,u,rfl⟩ := (c n).surj x
    exact (g k).span_send hm (h k) u
  · let t := (c n).descAdd (fun k => (g k).trace.toAddMonoidHom)
      (fun {a b} e => (g b).trace_send (g a) (m e))
    have e k x : t (send (h k) x) = (g k).trace x := (c n).descAdd_ι _ _ k x
    have smul r x : t (r • x) = (r : R) • t x := by
      obtain ⟨k,u,(he : send (h k) u = x)⟩ := (c n).surj x
      rw [← he,← map_smul,e,e,map_smul]
    refine ⟨⟨t,smul⟩,fun x hx => ?_⟩
    obtain ⟨k,hk⟩ := cover _ isCompact_singleton (singleton_subset_iff.mpr hx)
    rw [← send_gen s x (singleton_subset_iff.mp hk) (h k)]
    exact (e k _).trans ((g k).trace_gen ..)

lemma cover [MetrizableSpace X] [CompactSpace X]
    (P : Set X → Prop) (sub : ∀ {V}, P V → V ⊆ S)
    (shape : (∀ V, P V → IsOpen V) ∨ (∀ V, P V → IsClosed V))
    (inter : ∀ {V W}, P V → P W → P (V ∩ W))
    (cov : ∀ x ∈ S, ∃ V, P V ∧ x ∈ interior V)
    (localGood : ∀ V, P V → s.Good V) :
    s.Good S := by
  classical
  let I := {V // P V}
  have finite (F : Finset I) (v : I → Set X) (hv : ∀ i, P (v i)) :
      s.Good (⋃ i ∈ F, v i) := by
    induction F using Finset.induction_on generalizing v with
    | empty => simpa using (empty (s := s))
    | @insert a F _ ih =>
      rw [Finset.set_biUnion_insert]
      apply union (localGood _ (hv a)) (ih v hv)
      · simp only [inter_iUnion]
        exact ih _ fun i => inter (hv a) (hv i)
      rcases shape with o | c
      · exact Or.inl ⟨o _ (hv a), isOpen_iUnion fun i => isOpen_iUnion fun _ => o _ (hv i)⟩
      · exact Or.inr ⟨c _ (hv a), F.finite_toSet.isClosed_biUnion fun i _ => c _ (hv i)⟩
  apply directed (g := fun F => finite F Subtype.val Subtype.property)
  · exact fun F F' h => biUnion_mono h fun _ _ => Subset.rfl
  · exact fun _ => iUnion₂_subset fun i _ => sub i.property
  · intro K hK subK
    have covK : K ⊆ ⋃ i : I, interior i.1 := by
      intro x hx
      obtain ⟨V,hV,e⟩ := cov x (subK hx)
      exact mem_iUnion.mpr ⟨⟨V,hV⟩,e⟩
    obtain ⟨F,hF⟩ := hK.elim_finite_subcover _ (fun _ => isOpen_interior) covK
    exact ⟨F,hF.trans (iUnion₂_mono fun _ _ => interior_subset)⟩

lemma of_local [MetrizableSpace X] [CompactSpace X]
    (openS : IsOpen S)
    (h : ∀ x ∈ S, ∃ V, x ∈ interior V ∧
      ∀ W, IsOpen W → W ⊆ V → s.Good W) :
    s.Good S := by
  refine cover (fun V => V ⊆ S ∧ IsOpen V ∧ ∀ W, IsOpen W → W ⊆ V → s.Good W)
    (fun h => h.1) (Or.inl fun _ h => h.2.1) ?_ ?_ (fun _ h => h.2.2 _ h.2.1 Subset.rfl)
  · exact fun h k => ⟨inter_subset_left.trans h.1,h.2.1.inter k.2.1,
      fun _ o e => h.2.2 _ o (e.trans inter_subset_left)⟩
  · intro x hx
    obtain ⟨V,hxV,g⟩ := h x hx
    refine ⟨S ∩ interior V,⟨inter_subset_left,openS.inter isOpen_interior,
      fun _ o e => g _ o ((e.trans inter_subset_right).trans interior_subset)⟩,?_⟩
    rw [(openS.inter isOpen_interior).interior_eq]
    exact ⟨hx,hxV⟩

end Good
end Seeds
end Supp
end OAI.NumberTheory.Transcendence.Betti.Zone
