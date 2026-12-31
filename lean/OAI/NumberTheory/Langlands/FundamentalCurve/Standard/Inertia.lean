module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Middle
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The standard compact coefficient group at each deletion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shadow TopologicalSpace

namespace Circles

variable {G : Ground} {A : Arena G} (c : Circles A) (S : Set Nat.Primes)

/-- Time-zero stabilizer elements over retained places. -/
def fixers : Set G.K := {x | ∃ p ∈ S, ∃ a, c.over p a ∧ ((1,x) : G.Z) • a = a}

/-- Inertia subgroup (fc:standard:inertia). -/
def inertia : Subgroup G.K := (Subgroup.closure (c.fixers S)).topologicalClosure

instance : IsClosed (c.inertia S : Set G.K) := isClosed_closure

theorem generate : c.fixers S ⊆ (c.inertia S : Set G.K) :=
  Set.Subset.trans Subgroup.subset_closure (subset_closure (X := G.K))

theorem inertia_le (H : Subgroup G.K) (h : IsClosed (H : Set G.K)) :
    c.inertia S ≤ H ↔ c.fixers S ⊆ (H : Set G.K) :=
  ⟨fun f => Set.Subset.trans (c.generate S) f,
    fun k => Subgroup.topologicalClosure_minimal _ ((H.closure_le).mpr k) h⟩

instance : (c.inertia S).Normal := by
  constructor
  intro x hx y
  let H := (c.inertia S).comap ((MulAut.conj y).toMonoidHom)
  suffices c.inertia S ≤ H from this hx
  refine (c.inertia_le S _ ?_).mpr ?_
  · exact (show IsClosed (c.inertia S : Set G.K) from inferInstance).preimage
      (show Continuous (fun x => y*x*y⁻¹) from by fun_prop)
  · rintro x ⟨p,hp,a,ha,e⟩
    let z : G.Z := (1,y)
    change y*x*y⁻¹ ∈ c.inertia S
    refine c.generate S ⟨p,hp,_,c.action ha z,?_⟩
    have hz : (1,y*x*y⁻¹)*z = z*(1,x) := by ext <;> simp [z]
    rw [← mul_smul, hz, mul_smul, e]

theorem inertia_mono {T} (h : S ⊆ T) : c.inertia S ≤ c.inertia T := by
  refine (c.inertia_le _ _ inferInstance).mpr ?_
  rintro x ⟨p,hp,v⟩
  exact c.generate T ⟨p,h hp,v⟩

/-- Compact group K_S. -/
abbrev GroupAt := G.K ⧸ c.inertia S

example : CompactSpace (c.GroupAt S) := inferInstance
example : T2Space (c.GroupAt S) := inferInstance
example : MetrizableSpace (c.GroupAt S) := inferInstance

/-- Projection. -/
def proj : G.K →ₜ* c.GroupAt S := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩

theorem proj_surjective : Function.Surjective (c.proj S) :=
  (QuotientGroup.isQuotientMap_mk _).surjective

theorem proj_eq_one (x) : c.proj S x = 1 ↔ x ∈ c.inertia S := QuotientGroup.eq_one_iff x

variable {H : Type*} [Group H] [TopologicalSpace H]

/-- K_S-level condition. -/
def Factors (f : G.K →ₜ* H) : Prop := c.inertia S ≤ f.toMonoidHom.ker

/-- Descent when killing inertia. -/
def lift (f : G.K →ₜ* H) (h : c.Factors S f) : c.GroupAt S →ₜ* H :=
  ⟨QuotientGroup.lift _ _ h,
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr f.continuous⟩

theorem factors_proj : c.Factors S (c.proj S) :=
  fun _ hx => (c.proj_eq_one _ _).mpr hx

@[simp] theorem lift_proj (f : G.K →ₜ* H) (h) (x) :
    c.lift S f h (c.proj S x) = f x := rfl

theorem factors_iff [T2Space H] (f : G.K →ₜ* H) :
    c.Factors S f ↔ ∀ x ∈ c.fixers S, f x = 1 :=
  (c.inertia_le S _ (isClosed_eq f.continuous continuous_const)).trans
    ⟨fun h _ hx => h hx, fun h _ hx => h _ hx⟩

variable {S} {T : Set Nat.Primes}

/-- Change of deletion. -/
def forward (h : S ⊆ T) : c.GroupAt S →ₜ* c.GroupAt T :=
  c.lift _ _ ((c.inertia_mono _ h).trans (c.factors_proj _))

@[simp] theorem forward_proj (h : S ⊆ T) (x) : c.forward h (c.proj S x) = c.proj T x := rfl


end Circles

/-- Cofinite sets of primes. -/
abbrev Cof := {S : Set Nat.Primes // Sᶜ.Finite}

instance : Nonempty Cof := ⟨⟨Set.univ, by simp⟩⟩

def Cof.inter (S T : Cof) : Cof :=
  ⟨S.val ∩ T.val, by rw [Set.compl_inter]; exact S.property.union T.property⟩

namespace Circles
variable {G : Ground} {A : Arena G} (c : Circles A)

/-- The group K maps to the projective product. -/
def into : G.K →ₜ* (∀ S : Cof, c.GroupAt S.val) where
  toFun x S := c.proj S.val x
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul ..
  continuous_toFun := continuous_pi fun S => (c.proj S.val).continuous

theorem into_range (x) : x ∈ Set.range c.into ↔
    ∀ S T (h : S.val ⊆ T.val), c.forward h (x S) = x T := by
  refine ⟨?_, fun e => ?_⟩
  · rintro ⟨k,rfl⟩; intros; rfl
  let t (S : Cof) := {k | c.proj S.val k = x S}
  have cl S : IsClosed (t S) := isClosed_eq (c.proj S.val).continuous continuous_const
  have sub S T (h : S.val ⊆ T.val) : t S ⊆ t T :=
    fun k (hk : c.proj S.val k = x S) =>
      (congrArg (c.forward h) hk).trans (e S T h)
  obtain ⟨k,hk⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
    (fun S T => ⟨S.inter T, sub _ _ Set.inter_subset_left, sub _ _ Set.inter_subset_right⟩)
    (fun S => c.proj_surjective S.val (x S)) (fun S => (cl S).isCompact) cl
  exact ⟨k, funext (Set.mem_iInter.mp hk)⟩

/-- K identifies with the projective limit, given separating quotients
factoring after some deletion. -/
theorem isClosedEmbedding_into
    (sep : ∀ x y : G.K, x ≠ y →
      ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (f : G.K →ₜ* H) (S : Cof),
        c.Factors S.val f ∧ f x ≠ f y) :
    Topology.IsClosedEmbedding c.into := by
  apply c.into.continuous.isClosedEmbedding
  intro x y e
  by_contra ne
  obtain ⟨_,_,_,f,S,h,n⟩ := sep x y ne
  exact n (congrArg (c.lift S.val f h) (congrFun e S))

end Circles
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
