module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Supports.Support
public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Values
public import OAI.NumberTheory.Langlands.TraceSpectra
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.FRep.Basic

/-!
# Distinguishing Galois actions modulo geometric permutations
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open Module FRep
variable {k G I J : Type} [Field k] [Group G] {X Y : FRep k G}
  {a : I → G} {χ : I → k} {P : (I → k) → Prop}

variable {E : IntermediateField ℚ (AlgClosure ℚ)} {ι : AlgClosure ℚ →+* k} {s : G}

private theorem perm (hr : RootsOver ι E (X.roots s)) (σ : Gal(AlgClosure ℚ/E)) :
    ∃ e : Equiv.Perm (values X s),
      ∀ x, ∃ t, x.val = ι t ∧ (e x).val = ι (σ t) := by
  have sm := hr (ι.comp σ.toAlgHom.toRingHom) (fun t ht => congrArg ι (σ.commutes ⟨t,ht⟩))
  have aux (x : values X s) : ∃ t, x.val = ι t ∧ ι (σ t) ∈ values X s := by
    obtain ⟨m,hm,_⟩ := id sm
    have hx : x.val ∈ m.map ι := hm.symm ▸ x.property
    obtain ⟨t,ht,e⟩ := Multiset.mem_map.mp hx
    exact ⟨t,e.symm, (sm.mem_iff t).mp (e.symm ▸ x.property)⟩
  choose t eqn val using aux
  let f := fun x => (⟨_,val x⟩ : values X s)
  have inj : Function.Injective f := by
    intro x y e
    have : t x = t y := σ.injective (ι.injective (congrArg Subtype.val e))
    exact Subtype.ext (by rw [eqn x, eqn y, this])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun x => ⟨_,eqn x,rfl⟩⟩

private theorem fixed (hs : Split X (fun _ : Unit => s))
    (σ : Bool → Gal(AlgClosure ℚ/E))
    (e : Bool → Equiv.Perm (values X s)) (he : ∀ c, Realize (e c))
    (heq : ∀ x, ∃ u, ∀ c, ∃ t, (e c x).val = ι t ∧ σ c t = u)
    (hy : X.TensorGenerated Y) (n : ℕ)
    (t : AlgClosure ℚ) (ht : Y.char (s ^ n) = ι t) :
    σ false t = σ true t := by
  choose h hh using he
  let a := fun c => (h c)⁻¹ * s * h c
  let P := fun χ : Bool → k => ∃ u, ∀ c, ∃ v, χ c = ι v ∧ σ c v = u
  have x : Supports X a P := by
    obtain ⟨J,b,w,d,_⟩ := hs
    let r := fun j => (⟨_,mem_of_weight (d.mem j) ()⟩ : values X s)
    refine ⟨J,b, fun j c => (e c (r j)).val, ?_, fun j => heq (r j)⟩
    intro j c
    have v := hh c (r j) (b j) (d j ())
    unfold a
    rw [mul_assoc,map_mul,map_mul,End.mul_apply,End.mul_apply,v,map_smul,Representation.inv_self_apply]
  have y : Supports Y a P := by
    apply x.generated hy
    · exact ⟨1, fun _ => ⟨1,(map_one _).symm,map_one _⟩⟩
    · rintro χ ψ ⟨u,p⟩ ⟨v,q⟩
      refine ⟨u*v,fun c => ?_⟩
      obtain ⟨i,i1,i2⟩ := p c
      obtain ⟨j,j1,j2⟩ := q c
      exact ⟨i*j, by simp [i1,j1], by simp [i2,j2]⟩
    · rintro χ ⟨u,p⟩
      refine ⟨u⁻¹,fun c => ?_⟩
      obtain ⟨i,i1,i2⟩ := p c
      exact ⟨i⁻¹, by simp [i1], by simp [i2]⟩
  obtain ⟨J,b,w,d,p⟩ := y
  choose u hu using p
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite J
  have z (c) : σ c t = ∑ j, u j ^ n := by
    choose v v1 v2 using fun j => hu j c
    have tr := d.char_pow c n
    unfold a at tr
    have cp := conj_pow (a := (h c)⁻¹) (b := s) (i := n)
    rw [inv_inv] at cp
    rw [cp, char_conj', ht] at tr
    have e : t = ∑ j, v j ^ n := ι.injective (by simpa [v1] using tr)
    simp [e,v2]
  exact (z false).trans (z true).symm

/-- The Galois permutation modulo geometric ones determines action on traces of powers. -/
theorem perm_code (hs : Split X (fun _ : Unit => s)) (hr : RootsOver ι E (X.roots s)) :
    ∃ r : Gal(AlgClosure ℚ/E) → Equiv.Perm (values X s),
      ∀ σ τ u v, Realize u → Realize v → r σ * u = r τ * v →
      ∀ ⦃Y⦄, X.TensorGenerated Y → ∀ (n : ℕ) (t : AlgClosure ℚ),
        Y.char (s^n) = ι t → σ t = τ t := by
  choose r p using perm hr
  refine ⟨r, ?_⟩
  intro σ τ u v hu hv e Y y n t ht
  refine fixed hs (fun b => if b then τ else σ) (fun b => if b then v else u)
    (by rintro (_|_) <;> assumption) ?_ y n t ht
  intro x
  obtain ⟨i,i1,i2⟩ := p σ (u x)
  obtain ⟨j,j1,j2⟩ := p τ (v x)
  refine ⟨σ i, ?_⟩
  rintro (_|_)
  · exact ⟨i,i1,rfl⟩
  · exact ⟨j,j1,ι.injective (j2.symm.trans
      ((congrArg (fun g : Equiv.Perm _ => (g x).val) e.symm).trans i2))⟩
