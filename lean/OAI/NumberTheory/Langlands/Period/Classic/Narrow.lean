module
public import OAI.NumberTheory.Langlands.PeriodFinite

/-!
# Narrowing Frobenius-stable periods
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Classic

variable {k E A B X G : Type} [Field k] [Field E] [Algebra k E]
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup X] [Module E X] [Group G]

open Function

variable (E X) in
def Extending (V : Submodule k A) : Submodule E (PT k E X A) :=
  (PT.map LinearMap.id V.subtype).range

namespace Extending
variable {V W : Submodule k A} {x : PT k E X A}

lemma test (f : A →ₗ[k] B) (ex : Exact V.subtype f) :
    PT.map LinearMap.id f x = 0 ↔ x ∈ Extending E X V := PT.exact_right E X ex x

lemma ker :
    PT.map LinearMap.id V.mkQ x = 0 ↔ x ∈ Extending E X V :=
  test _ (fun y => by simp)


lemma compose {D : Type} [AddCommGroup D] [Module k D]
    (g : B →ₗ[k] D) (f : A →ₗ[k] B) (x : PT k E X A) :
    PT.map LinearMap.id g (PT.map LinearMap.id f x) =
      PT.map LinearMap.id (g.comp f) x := PT.map_map ..

lemma mono (le : V ≤ W) :
    Extending E X V ≤ Extending E X W := by
  rintro _ ⟨x,rfl⟩
  exact ⟨PT.map LinearMap.id (Submodule.inclusion le) x, PT.map_map ..⟩

lemma meet (h : x ∈ Extending E X V) (g : x ∈ Extending E X W) :
    x ∈ Extending E X (V ⊓ W) := by
  have ex : Exact (Submodule.inclusion (inf_le_left : V ⊓ W ≤ V)) (W.mkQ.comp V.subtype) := by
    intro y
    rw [LinearMap.comp_apply,← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact ⟨fun hy => ⟨⟨y.val,y.property,hy⟩,rfl⟩,by rintro ⟨z,rfl⟩; exact z.property.2⟩
  obtain ⟨y,rfl⟩ := h
  rw [← ker,compose] at g
  obtain ⟨z,rfl⟩ := (PT.exact_right E X ex y).mp g
  exact ⟨z,by rw [compose,show V.subtype.comp (Submodule.inclusion (inf_le_left : V ⊓ W ≤ V)) = (V ⊓ W).subtype from rfl]⟩

lemma map (f : A →ₗ[k] B) (hx : x ∈ Extending E X V) :
    PT.map LinearMap.id f x ∈ Extending E X (V.map f) := by
  obtain ⟨x,rfl⟩ := hx
  refine ⟨PT.map LinearMap.id ((f.comp V.subtype).codRestrict (V.map f) (fun v => ⟨_,v.property,rfl⟩)) x,?_⟩
  rw [compose,compose]
  rfl

lemma small_one (x : PT k E X A) : ∃ V : Submodule k A, V.FG ∧ x ∈ Extending E X V := by
  induction x using PT.induction_on with
  | zero => exact ⟨⊥, Submodule.fg_bot, zero_mem _⟩
  | tmul x a =>
    exact ⟨_,Submodule.fg_span_singleton a,
      PT.tmul k E x ⟨a,Submodule.mem_span_singleton_self a⟩,PT.map_tmul ..⟩
  | add x y hx hy =>
    obtain ⟨V,f,m⟩ := hx
    obtain ⟨W,g,n⟩ := hy
    exact ⟨V ⊔ W,f.sup g,add_mem (mono le_sup_left m) (mono le_sup_right n)⟩

lemma small {U : Submodule E (PT k E X A)} (fin : U.FG) :
    ∃ V : Submodule k A, V.FG ∧ U ≤ Extending E X V := by
  classical
  obtain ⟨s,rfl⟩ := fin
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥,Submodule.fg_bot,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨V,f,m⟩ := ih
    obtain ⟨W,g,n⟩ := small_one a
    rw [Finset.coe_insert,Submodule.span_insert]
    exact ⟨W ⊔ V,g.sup f,sup_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mono le_sup_left n)))
      (m.trans (mono le_sup_right))⟩

lemma opt {T : Type} (s : Set T) (v : T → ℕ) (h : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, v x ≤ v y := by
  classical
  have w : ∃ n, ∃ x ∈ s, v x = n := by obtain ⟨x,hx⟩ := h; exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,e⟩ := Nat.find_spec w
  exact ⟨x,hx,fun y hy => e.trans_le (Nat.find_min' w ⟨y,hy,rfl⟩)⟩

lemma least {U : Submodule E (PT k E X A)} (fin : U.FG) :
    ∃ V : Submodule k A, V.FG ∧ U ≤ Extending E X V ∧
      ∀ W, U ≤ Extending E X W → V ≤ W := by
  obtain ⟨V,⟨f,m⟩,min⟩ := opt
    {V : Submodule k A | V.FG ∧ U ≤ Extending E X V}
    (fun V => Module.finrank k V) (small fin)
  refine ⟨V,f,m,fun W n => ?_⟩
  have : Module.Finite k V := Module.Finite.iff_fg.mpr f
  have e : V ⊓ W = V := Submodule.eq_of_le_of_finrank_le inf_le_left
    (min _ ⟨f.of_le inf_le_left, fun _ hx => meet (m hx) (n hx)⟩)
  rw [← e]
  exact inf_le_right

end Extending

variable (X₀ : FRep E G)


variable {σ : Representation k G A} {τ : Representation k G B}

def induced (f : A →ₗ[k] B) (hf : ∀ g x, f (σ g x) = τ g (f x)) :
    (X₀.periods σ) →ₗ[E] (X₀.periods τ) :=
  (PT.map LinearMap.id f).restrict (fun _ => FRep.map_right_mem_periods f hf)

lemma inj (f : A →ₗ[k] B) (hf : ∀ g x, f (σ g x) = τ g (f x)) (i : Injective f) :
    Injective (induced X₀ f hf) :=
  fun _ _ e => Subtype.ext (PT.map_injective (f:=LinearMap.id) injective_id i
    (congrArg (fun y : X₀.periods τ => y.val) e))

lemma narrow_periods
    (f : A →ₗ[k] B) (hf : ∀ g x, f (σ g x) = τ g (f x)) (i : Injective f)
    (F : B →ₗ[k] B) (eq : ∀ g x, F (τ g x) = τ g (F x)) (injF : Injective F)
    (narrow : ∀ V : Submodule k B, V.FG →
      (∀ x ∈ V, ∃ y ∈ V, F y = x) → V ≤ f.range)
    (fin : FiniteDimensional E (X₀.periods τ)) :
    Bijective (induced X₀ f hf) := by
  obtain ⟨V,hv,m,min⟩ := Extending.least (Module.Finite.iff_fg.mp fin)
  have back : V ≤ V.map F := by
    apply min
    intro y hy
    obtain ⟨z,e⟩ := LinearMap.surjective_of_injective (inj X₀ F eq injF) ⟨y,hy⟩
    have ez : PT.map LinearMap.id F z.val = y := congrArg Subtype.val e
    rw [← ez]
    exact Extending.map F (m z.property)
  have le := narrow V hv (fun _ hx => back hx)
  refine ⟨inj X₀ f hf i, ?_⟩
  rintro ⟨y,hy⟩
  have w : y ∈ Extending E X₀ f.range := Extending.mono le (m hy)
  have ex : Exact f f.range.mkQ := fun _ => by simp [← LinearMap.mem_range]
  obtain ⟨x,rfl⟩ := (PT.exact_right E X₀ ex y).mp (Extending.ker.mpr w)
  refine ⟨⟨x,fun g => ?_⟩,rfl⟩
  apply PT.map_injective (f:=LinearMap.id) (E:=E) injective_id i
  conv_rhs => rw [← hy g]
  rw [FRep.diag_apply,FRep.diag_apply,PT.map_map,PT.map_map,
    show f.comp (σ g) = (τ g).comp f from LinearMap.ext (hf g),
    LinearMap.id_comp,LinearMap.comp_id]
