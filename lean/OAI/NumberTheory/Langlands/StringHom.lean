module

public import OAI.NumberTheory.Langlands.WD.StringCoords
public import OAI.NumberTheory.Langlands.WD.Endpoints

/-!
# Maps from a string
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

variable (X : FRep k W) (hx : X.OpenKer) (m : ℕ) {A : WD k W}

/-- Extending a linear map from the generators by monodromy powers. -/
def extendLinear (A : WD k W) (f : X →ₗ[k] A) : string X hx m →ₗ[k] A :=
  ∑ i : Fin (m + 1), (A.N ^ i.val) ∘ₗ f ∘ₗ (coord X hx m i).toLinearMap

theorem extendLinear_gen (f : X →ₗ[k] A) (i : ℕ)
    (hi : i ≤ m) (x : X) :
    extendLinear X hx m A f (gen X hx m i x) = (A.N ^ i) (f x) := by
  rw [extendLinear, LinearMap.sum_apply, Finset.sum_eq_single ⟨i, Nat.lt_succ_of_le hi⟩]
  · change (A.N ^ i) (f (gen X hx m i x ⟨i, Nat.lt_succ_of_le hi⟩)) = _
    rw [gen_apply, ite_eq_left rfl]
  · intro j _ hj
    change (A.N ^ j.val) (f (gen X hx m i x j)) = 0
    rw [gen_apply, ite_eq_right (fun h => hj (Fin.ext h)), map_zero, map_zero]
  · simp

theorem extendLinear_gen_all (f : X →ₗ[k] A)
    (hf : ∀ x, (A.N ^ (m + 1)) (f x) = 0)
    (i : ℕ) (x : X) :
    extendLinear X hx m A f (gen X hx m i x) = (A.N ^ i) (f x) := by
  obtain hi | hi := le_or_gt i m
  · exact extendLinear_gen _ _ _ _ _ hi _
  · rw [gen_of_lt _ _ _ hi, map_zero]
    exact (A.mem_kerPow.mp (A.kerPow_mono hi (hf x))).symm

/-- A morphism from a string is specified by the map on head generators,
which should be Weil-equivariant and land in ker(N^(m+1)). -/
def fromString (A : WD k W) (f : X.Hom A.r)
    (hf : ∀ x, (A.N ^ (m + 1)) (f x) = 0) :
    (string X hx m).Hom A := by
  let l := extendLinear X hx m A f.toLinearMap
  have hl (i : ℕ) (x : X) : l (gen X hx m i x) = (A.N ^ i) (f x) :=
    extendLinear_gen_all _ _ _ _ hf i x
  refine .ofLinear l (fun g y => ?_) (fun y => ?_)
  · induction y using string_induction with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
    | gen i _ x => rw [ρ_gen, hl, hl, map_smul, f.comm, map_smul, A.relation_power]
  · induction y using string_induction with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
    | gen i _ x => rw [N_gen, hl, hl, pow_succ']; rfl

theorem fromString_gen (A : WD k W) (f : X.Hom A.r)
    (hf : ∀ x, (A.N ^ (m + 1)) (f x) = 0)
    (i : ℕ) (x : X) :
    fromString X hx m A f hf (gen X hx m i x) = (A.N ^ i) (f x) :=
  extendLinear_gen_all _ _ _ f.toLinearMap hf i x

theorem fromString_head (A : WD k W) (f : X.Hom A.r)
    (hf : ∀ x, (A.N ^ (m + 1)) (f x) = 0) (x : X) :
    fromString X hx m A f hf (gen X hx m 0 x) = f x := by
  rw [fromString_gen, pow_zero]; rfl

variable {X hx m} in
theorem Hom.ext_string {f g : (string X hx m).Hom A}
    (h : ∀ x, f (gen X hx m 0 x) = g (gen X hx m 0 x)) : f = g := by
  apply Hom.ext
  intro y
  induction y using string_induction with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | gen i _ x => rw [gen_eq X hx m i, map_N_pow, map_N_pow, h]

/-- The universal property as a linear equivalence. -/
def stringHom (A : WD k W) :
    (string X hx m).Hom A ≃ₗ[k] X.Hom (A.r.sub (A.kerPow (m + 1))) := by
  let toFun (f : (string X hx m).Hom A) : X.Hom (A.r.sub (A.kerPow (m + 1))) :=
    FRep.Hom.codRestrict (f.r.comp (head X hx m)) _ fun x => by
      change (A.N ^ (m + 1)) (f (gen X hx m 0 x)) = 0
      rw [← f.map_N_pow, N_string_pow, LinearMap.zero_apply, map_zero]
  refine
    { toFun
      invFun := fun g => fromString X hx m A ((A.r.subtype _).comp g)
        (fun x => (g x).property)
      left_inv := fun f => Hom.ext_string fun x => ?_
      right_inv := fun g => DFunLike.ext _ _ fun x => Subtype.ext ?_
      map_add' := fun _ _ => DFunLike.ext _ _ fun _ => rfl
      map_smul' := fun _ _ => DFunLike.ext _ _ fun _ => rfl }
  · erw [fromString_head]; rfl
  · change fromString X hx m A ((A.r.subtype _).comp g) _ (gen X hx m 0 x) = (g x).val
    erw [fromString_head]; rfl

@[simp] theorem stringHom_val (f : (string X hx m).Hom A) (x : X) :
    (stringHom X hx m A f x).val = f (gen X hx m 0 x) := rfl

/-! ### Functoriality -/

section
variable {X Y : FRep k W} (hx : X.OpenKer) (hy : Y.OpenKer) (m : ℕ)

/-- Map on strings induced by a Weil map. -/
def stringMap (f : X.Hom Y) : (string X hx m).Hom (string Y hy m) := by
  let l : string X hx m →ₗ[k] string Y hy m :=
    LinearMap.pi fun i => f.toLinearMap ∘ₗ LinearMap.proj i
  refine .ofLinear l (fun g x => funext fun i => ?_) (fun x => funext fun i => ?_)
  · change f ((string X hx m).r.ρ g x i) = _
    rw [ρ_string, map_smul, f.comm, ρ_string]; rfl
  · change f ((string X hx m).N x i) = _
    cases i using Fin.cases
    · rw [N_string_zero, map_zero, N_string_zero]
    · rw [N_string_succ, N_string_succ]; rfl

theorem stringMap_apply (f : X.Hom Y) (x : string X hx m) (i : Fin (m + 1)) :
    stringMap hx hy m f x i = f (x i) := rfl

theorem stringMap_gen (f : X.Hom Y) (i : ℕ) (x : X) :
    stringMap hx hy m f (gen X hx m i x) = gen Y hy m i (f x) := by
  funext j
  rw [stringMap_apply, gen_apply, gen_apply]
  split
  · rfl
  · exact map_zero f

def stringCongr (e : X.Equiv Y) : (string X hx m).Equiv (string Y hy m) :=
  ⟨FRep.Equiv.piCongr fun i : Fin (m + 1) => e.tateWeil i.val,
    (stringMap hx hy m e.toIntertwiningMap).map_N⟩

theorem stringCongr_apply (e : X.Equiv Y) (x : string X hx m) (i : Fin (m + 1)) :
    stringCongr hx hy m e x i = e (x i) := rfl

theorem _root_.OAI.NumberTheory.Langlands.FRep.Iso.string : X.Iso Y → (string X hx m).Iso (string Y hy m)
  | ⟨e⟩ => (stringCongr hx hy m e).iso

theorem shortExact_string {Z : FRep k W} (hz : Z.OpenKer)
    {i : X.Hom Y} {p : Y.Hom Z} (h : FRep.ShortExact i p) :
    ShortExact (stringMap hx hy m i) (stringMap hy hz m p) where
  injective := fun _ _ he => funext fun j => h.injective (congrFun he j)
  surjective := fun z => ⟨fun j => (h.surjective (z j)).choose,
    funext fun j => (h.surjective (z j)).choose_spec⟩
  exact y := by
    constructor
    · intro he
      have h (j) := (h.exact (y j)).mp (congrFun he j)
      exact ⟨fun j => (h j).choose, funext fun j => (h j).choose_spec⟩
    · rintro ⟨x, rfl⟩
      exact funext fun j => h.zero (x j)

end

end OAI.NumberTheory.Langlands.WD
