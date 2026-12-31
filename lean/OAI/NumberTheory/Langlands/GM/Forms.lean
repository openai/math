module

public import OAI.NumberTheory.Langlands.GM.Fixed
public import OAI.NumberTheory.Langlands.GMMatrix

/-!
# Equations and functions over subfields

Fixed-field rationality gives rational equations, not just invariance of the point set.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM


open LAG Set

variable {k : Type} [Field k] {B : Subfield k}

/-- Galois stability of a subspace. -/
def StableSpace (B : Subfield k) {ι : Type*} (S : Submodule k (ι → k)) : Prop :=
  ∀ σ, Fixes B σ → ∀ x ∈ S, σ ∘ x ∈ S

namespace StableSpace

variable {ι : Type*} {S : Submodule k (ι → k)}

theorem mono (h : StableSpace B S) {E : Subfield k} (he : B ≤ E) : StableSpace E S :=
  fun σ hs => h σ (hs.mono he)

variable [IsAlgClosed k] [CharZero k] [Finite ι]

theorem le_of_rational (h : StableSpace B S) (V : Submodule k (ι → k))
    (hv : ∀ x ∈ S, (∀ i, x i ∈ B) → x ∈ V) : S ≤ V := by
  suffices aux : ∀ s : Set ι, ∀ x ∈ S, (∀ i ∉ s, x i = 0) → x ∈ V from
    fun x hx => aux univ x hx (by simp)
  intro s
  induction s using WellFoundedLT.induction with
  | ind s ih =>

    have del (y : ι → k) (hy : y ∈ S) (hs : ∀ i ∉ s, y i = 0)
        (j : ι) (hj : j ∈ s) (hz : y j = 0) : y ∈ V := by
      apply ih _ (sdiff_singleton_ssubset.mpr hj) y hy
      intro i hi
      by_cases e : i = j
      · exact e.symm ▸ hz
      · exact hs i (fun his => hi ⟨his,e⟩)
    intro x hx hs
    by_cases h0 : ∀ i, x i = 0
    · rw [show x = 0 by ext; apply h0]
      exact V.zero_mem
    obtain ⟨i,hi⟩ := not_forall.mp h0
    let y := (x i)⁻¹ • x
    have hy := S.smul_mem (x i)⁻¹ hx
    have ys : ∀ i ∉ s, y i = 0 := fun j hj => by simp [y,hs j hj]
    have yi : y i = 1 := inv_mul_cancel₀ hi
    by_cases e : ∀ j σ, Fixes B σ → σ (y j) = y j
    · simpa [y,hi] using V.smul_mem (x i) (hv y hy fun j => mem_of_fix (e j))
    push Not at e
    obtain ⟨j,σ,hσ,ne⟩ := e
    let z := σ ∘ y - y
    have hz := S.sub_mem (h _ hσ y hy) hy
    have zs : ∀ i ∉ s, z i = 0 := fun a ha => by simp [z,ys a ha]
    have zj : z j ≠ 0 := sub_ne_zero.mpr ne
    have zv := del z hz zs i (by_contra fun his => hi (hs _ his)) (by simp [z,yi])

    have h' : x - (x j/z j) • z ∈ V := del _ (S.sub_mem hx (S.smul_mem _ hz))
      (fun a ha => by simp [hs a ha,zs a ha])
      j (by_contra fun hjs => zj (zs _ hjs)) (by simp [zj])
    simpa using V.add_mem h' (V.smul_mem (x j/z j) zv)

theorem span (h : StableSpace B S) :
    Submodule.span k {x ∈ S | ∀ i, x i ∈ B} = S :=
  le_antisymm (Submodule.span_le.mpr (fun _ hx => hx.1))
    (h.le_of_rational _ (fun _ hx hi => Submodule.subset_span ⟨hx,hi⟩))

open Module in
theorem basis (h : StableSpace B S) :
    ∃ b : Basis (Fin (finrank k S)) k S, ∀ j i, (b j).val i ∈ B := by
  obtain ⟨t,ht,eq,li⟩ := exists_linearIndependent k {x ∈ S | ∀ i, x i ∈ B}
  let e := LinearEquiv.ofEq _ S (show Submodule.span k (range ((↑) : t → _)) = _ by
    rw [Subtype.range_val,eq,h.span])
  let b := (Basis.span li).map e
  refine ⟨b.reindex (b.indexEquiv (finBasis k S)),fun j i => ?_⟩
  rw [Basis.reindex_apply,Basis.map_apply,Basis.span_apply]
  exact (ht (Subtype.property _)).2 i

end StableSpace

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Polynomial expressions in entries and inverse entries. -/
def formulas (n : Type) [Fintype n] [DecidableEq n] (B : Subfield k) :
    Subring (Gl n k → k) :=
  Subring.closure (glGenerators k n ∪ {f | ∃ a ∈ B, f = fun _ => a})

theorem const_formulas {a : k} (ha : a ∈ B) :
    (fun _ => a) ∈ formulas n B :=
  Subring.subset_closure (.inr ⟨a,ha,rfl⟩)

theorem fix_formulas {p : Gl n k → k} (hp : p ∈ formulas n B)
    {σ : k ≃+* k} (h : Fixes B σ) (x : Gl n k) : σ (p x) = p (glCongr σ x) := by
  induction hp using Subring.closure_induction with
  | mem _ hp =>
    rcases hp with (⟨i,j,rfl⟩|⟨i,j,rfl⟩)|⟨a,ha,rfl⟩
    · rfl
    · simp only [← map_inv]; rfl
    · exact h a ha
  | _ => simp [*]

theorem regular_formulas {p : Gl n k → k} (hp : p ∈ formulas n B) :
    Regular k p := by
  rw [regular_iff_mem,coord_gl_eq_adjoin]
  refine Subring.closure_le (t := (Algebra.adjoin k _).toSubring) |>.mpr ?_ hp
  rintro f (hf|⟨a,-,rfl⟩)
  · exact Algebra.subset_adjoin hf
  · exact (Algebra.adjoin k _).algebraMap_mem a

private def Expansion (B : Subfield k) (f : Gl n k → k) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → Gl n k → k), (∀ i, p i ∈ formulas n B) ∧
    ∃ (c : ι → k), ∀ x, f x = ∑ i, c i * p i x

private theorem expand (B : Subfield k) {f : Gl n k → k} (hf : Regular k f) :
    Expansion B f := by
  refine regular_gl_induction (P := Expansion B) ?_ ?_ ?_ ?_ ?_ hf
  · intro a
    exact ⟨Unit,inferInstance,fun _ => 1, fun _ => one_mem _,fun _ => a,by simp⟩
  · intro i j
    exact ⟨Unit,inferInstance,_,fun _ => Subring.subset_closure (.inl (.inl ⟨i,j,rfl⟩)),
      1, by simp⟩

  · intro i j
    exact ⟨Unit,inferInstance,_,fun _ => Subring.subset_closure (.inl (.inr ⟨i,j,rfl⟩)),
      1, by simp⟩
  · rintro f g ⟨i,_,p,hp,c,hc⟩ ⟨j,_,q,hq,d,hd⟩
    exact ⟨i ⊕ j,inferInstance,Sum.elim p q,Sum.rec hp hq,Sum.elim c d,
      by simp [hc,hd,Fintype.sum_sum_type]⟩
  · rintro f g ⟨i,_,p,hp,c,hc⟩ ⟨j,_,q,hq,d,hd⟩
    exact ⟨i × j,inferInstance,fun a => p a.1 * q a.2,fun a => mul_mem (hp _) (hq _),
      fun a => c a.1 * d a.2,
      by intro; rw [Pi.mul_apply,hc,hd,Finset.sum_mul]; simp [Finset.mul_sum,
        Fintype.sum_prod_type,mul_mul_mul_comm]⟩

variable {s : Set (Gl n k)}

def Invariant (B : Subfield k) (s : Set (Gl n k)) : Prop :=
  ∀ σ, Fixes B σ → MapsTo (glCongr σ) s s

variable [IsAlgClosed k] [CharZero k]

private def combine {ι : Type} [Fintype ι] (p : ι → Gl n k → k) (x : Gl n k) :
    (Option ι → k) →ₗ[k] k where
  toFun c := ∑ i, c (some i) * p i x
  map_add' := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by simp [Finset.mul_sum,mul_assoc]

private theorem descend (hs : Invariant B s) {f : Gl n k → k} (hf : Regular k f)
    (h : ∀ σ, Fixes B σ → ∀ x ∈ s, σ (f x) = f (glCongr σ x)) :
    (∃ p ∈ formulas n B, EqOn p f s) ∧
    (EqOn f 0 s → ∀ x, f x ≠ 0 → ∃ p ∈ formulas n B, EqOn p 0 s ∧ p x ≠ 0) := by
  obtain ⟨ι,_,p,hp,c,hc⟩ := expand B hf
  let S : Submodule k (Option ι → k) :=
    { carrier := {d | ∀ x ∈ s, combine p x d = d none * f x}
      zero_mem' := by simp
      add_mem' := fun ha hb x hx => by simp [ha x hx,hb x hx,add_mul]
      smul_mem' := fun _ _ ha x hx => by simp [ha x hx,mul_assoc] }
  have st : StableSpace B S := by
    intro σ hσ d hd x hx
    obtain ⟨x,rfl⟩ := (glCongr σ).surjective x
    have hx' := hs _ hσ.symm hx
    rw [← symm_glCongr, MulEquiv.symm_apply_apply] at hx'
    have e := congrArg σ (hd x hx')
    simp only [combine,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_mul,h σ hσ x hx'] at e
    simp only [fun i => fix_formulas (hp i) hσ x] at e
    exact e
  let a : Option ι → k := Option.elim' 1 c
  have e (x) : combine p x a = f x := (hc x).symm
  have ha : a ∈ S := fun x _ => by rw [e]; exact (one_mul _).symm
  have pick (L : (Option ι → k) →ₗ[k] k) (hn : L a ≠ 0) :
      ∃ d ∈ S, (∀ i, d i ∈ B) ∧ (fun x => combine p x d) ∈ formulas n B ∧ L d ≠ 0 := by
    by_contra! z
    apply hn
    exact st.le_of_rational (LinearMap.ker L) (fun d hd hi => z d hd hi (by
      rw [show (fun x => combine p x d) = ∑ i, (fun _ => d (some i)) * p i from
        funext fun x => by rw [Finset.sum_apply]; rfl]
      exact sum_mem fun _ _ => mul_mem (const_formulas (hi _)) (hp _))) ha
  constructor
  · obtain ⟨d,hd,hi,hp,ne⟩ := pick (LinearMap.proj none) one_ne_zero
    exact ⟨_,mul_mem (const_formulas (inv_mem (hi none))) hp, fun x hx => by
      rw [Pi.mul_apply,hd x hx]
      exact inv_mul_cancel_left₀ ne _⟩
  · intro hz x hx
    obtain ⟨d,hd,-,hp,ne⟩ := pick (combine p x) (by rwa [e])
    exact ⟨_,hp,fun y hy => by simp only [hd y hy,hz hy,Pi.zero_apply,mul_zero],ne⟩

theorem Invariant.mem_closure (hs : Invariant B s) (x : Gl n k) :
    x ∈ zClosure k s ↔ ∀ p ∈ formulas n B, (∀ y ∈ s, p y = 0) → p x = 0 := by
  refine ⟨fun hx p hp => hx (regular_formulas hp).mem,fun h f hf hz => ?_⟩
  by_contra ne
  have d := descend hs (regular_iff_mem.mpr hf)
    (fun σ hσ y hy => by rw [hz y hy,hz _ (hs _ hσ hy),map_zero])
  obtain ⟨p,hp,hz',hne⟩ := d.2 (fun _ hy => hz _ hy) x ne
  exact hne (h p hp fun _ hy => hz' hy)

theorem Invariant.formula (hs : Invariant B s) {f : s → k} (hf : Regular k f)
    (h : ∀ σ, Fixes B σ → ∀ x y : s, glCongr σ x.val = y.val → σ (f x) = f y) :
    ∃ p ∈ formulas n B, ∀ x : s, p x = f x := by
  obtain ⟨g,hg,e⟩ := hf.extend_subtype
  have d := descend hs hg (fun σ hσ x hx => by
    simpa only [← e] using h σ hσ ⟨_,hx⟩ ⟨_,hs _ hσ hx⟩ rfl)
  obtain ⟨p,hp,he⟩ := d.1
  exact ⟨p,hp,fun x => (he x.property).trans (e x)⟩

variable {G : Subgroup (Gl n k)}

omit [IsAlgClosed k] [CharZero k] in
theorem Stable.invariant (h : Stable B G) : Invariant B (G : Set (Gl n k)) :=
  fun σ hσ _ hx => h σ hσ _ hx

theorem Stable.equations (h : Stable B G) (hc : ZClosed k (G : Set (Gl n k)))
    (x : Gl n k) :
    x ∈ G ↔ ∀ p ∈ formulas n B, (∀ y ∈ G, p y = 0) → p x = 0 :=
  (show x ∈ G ↔ x ∈ zClosure k (G : Set (Gl n k)) from
    ⟨fun hx => subset_zClosure hx,fun hx => hc hx⟩).trans (h.invariant.mem_closure _)

theorem Realizes.formula {V : FRep k G} {ι : Type} [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι k V} (h : Realizes B V b) (hv : V.Algebraic)
    (hg : Stable B G) (i j : ι) :
    ∃ p ∈ formulas n B, ∀ x : G, p x.val = V.toMatrix b x i j :=
  hg.invariant.formula (((V.algebraic_iff_toMatrix b).mp hv).matrix_elem i j)
    (fun σ hσ x y e => congrArg (fun m => m i j) (h σ hσ x y e))

end OAI.NumberTheory.Langlands.GM
