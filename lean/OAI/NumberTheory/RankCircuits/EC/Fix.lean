module
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import OAI.NumberTheory.RankCircuits.EC.Extend
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Finite number fields from finite-index stabilizers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC
namespace Aut

abbrev G := ℂ ≃+* ℂ

def fixes (S : Subfield ℂ) : Subgroup G where
  carrier := {g | ∀ x ∈ S, g x = x}
  mul_mem' a b x h := (congrArg _ (b x h)).trans (a x h)
  one_mem' _ _ := rfl
  inv_mem' {g} h x hx := g.symm_apply_eq.mpr (h x hx).symm

variable {S : Subfield ℂ}

def Stable (S : Subfield ℂ) : Prop :=
  ∀ (g : G) x, x ∈ S → g x ∈ S

namespace Stable

def restrict (h : Stable S) : G →* Gal(S/ℚ) where
  toFun g := {
    toFun x := ⟨g x,h g x x.property⟩
    invFun x := ⟨g.symm x,h g.symm x x.property⟩
    left_inv _ := Subtype.ext (g.symm_apply_apply _)
    right_inv _ := Subtype.ext (g.apply_symm_apply _)
    map_mul' _ _ := Subtype.ext (map_mul g _ _)
    map_add' _ _ := Subtype.ext (map_add g _ _)
    commutes' q := Subtype.ext (map_ratCast g q) }
  map_one' := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl

lemma index (h : Stable S) :
    (fixes S).index = Nat.card h.restrict.range := by
  rw [← Subgroup.index_ker]
  congr 1
  ext g
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff]
  simp only [Subtype.forall, Subtype.ext_iff]
  rfl

open IntermediateField in
lemma fixedField (h : Stable S) :
    fixedField h.restrict.range = ⊥ := by
  refine le_bot_iff.mp fun x hx => ?_
  obtain ⟨q,hq⟩ := exists_of_fixed (algebraMap ℚ ℂ) (z := x)
    (fun g _ => congrArg Subtype.val (hx ⟨_,g,rfl⟩))
  exact ⟨q,Subtype.ext hq⟩

lemma arithmetic (h : Stable S) (hi : (fixes S).index ≠ 0) :
    NumberField S ∧ IsGalois ℚ S ∧ Module.finrank ℚ S = (fixes S).index := by
  rw [h.index] at *
  have := Nat.finite_of_card_ne_zero hi
  let := Fintype.ofFinite h.restrict.range
  have e : Module.finrank ℚ S = Nat.card h.restrict.range := by
    rw [← IntermediateField.finrank_bot', ← h.fixedField, Nat.card_eq_fintype_card]
    exact FixedPoints.finrank_eq_card _ _
  have := Module.finite_of_finrank_pos (e.symm ▸ Nat.pos_of_ne_zero hi :
    0 < Module.finrank ℚ S)
  refine ⟨.mk,?_,e⟩
  rw [← isGalois_iff_isGalois_bot, ← h.fixedField]
  exact IsGalois.of_fixed_field S h.restrict.range

end Stable

lemma stable_closure {s : Set ℂ} (h : ∀ (g : G) x, x ∈ s → g x ∈ Subfield.closure s) :
    Stable (Subfield.closure s) := by
  intro g x hx
  have : Subfield.closure s ≤ (Subfield.closure s).comap g.toRingHom :=
    Subfield.closure_le.mpr fun x hx => h g x hx
  exact this hx

lemma fixes_closure {s : Set ℂ} {g : G} (h : ∀ x ∈ s, g x = x) :
    g ∈ fixes (Subfield.closure s) :=
  fun _ hx => RingHom.eqOn_field_closure (f:=g.toRingHom) (g:=RingHom.id _) (fun x => h x) hx

lemma fixes_finite {s : Set ℂ} (hs : s.Finite) (h : ∀ (g : G) x, x ∈ s → g x ∈ s) :
    ∃ H : Subgroup G, H.index ≠ 0 ∧ ∀ g ∈ H, ∀ x ∈ s, g x = x := by
  let := hs.fintype
  let f : G →* Equiv.Perm s := MonoidHom.mk' (fun g =>
    { toFun := fun x => ⟨g x,h _ _ x.property⟩
      invFun := fun x => ⟨g.symm x,h _ _ x.property⟩
      left_inv := fun _ => Subtype.ext (g.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (g.apply_symm_apply _) })
    fun _ _ => Equiv.ext fun _ => rfl
  refine ⟨f.ker,by rw [Subgroup.index_ker]; exact Nat.card_pos.ne',?_⟩
  intro g hg x hx
  exact congrArg (fun e : Equiv.Perm s => (e ⟨x,hx⟩).val) (MonoidHom.mem_ker.mp hg)

lemma kill {A : Type*} [Group A] {H : Subgroup G} (f : H → A)
    (hf : ∀ g h, f (g*h) = f g * f h) :
    ∃ K : Subgroup G, ∃ e : K ≤ H, K.index ∣ H.index * Nat.card A ∧
      ∀ g hg, f ⟨g,e hg⟩ = 1 := by
  let F := MonoidHom.mk' f hf
  refine ⟨F.ker.map H.subtype, ?le, ?_, ?_⟩
  case le => rintro _ ⟨x,_,rfl⟩; exact x.property
  · rw [Subgroup.index_map_subtype,Subgroup.index_ker,mul_comm]

    exact mul_dvd_mul_left _ F.range.card_subgroup_dvd_card
  · rintro _ ⟨x,h,rfl⟩
    exact h

lemma radicals {ι : Type*} [Finite ι] {n : ℕ} [NeZero n] {H : Subgroup G}
    (μ : ∀ g ∈ H, ∀ z : ℂ, z ^ n = 1 → g z = z)
    (x : ι → ℂ)
    (hx : ∀ g ∈ H, ∀ i, (g (x i) / x i) ^ n = 1) :
    ∃ K : Subgroup G, K ≤ H ∧ K.index ∣ H.index * n ^ Nat.card ι ∧
      ∀ g ∈ K, ∀ i, g (x i) = x i := by
  let f (g : H) (i) := rootsOfUnity.mkOfPowEq _ (hx _ g.property i)
  have nz (i) : x i ≠ 0 := by
    intro he
    simpa [he,zero_pow (NeZero.ne n)] using hx 1 H.one_mem i
  obtain ⟨K,hK,d,F⟩ := kill f (by
    intro g h
    funext i
    apply Subtype.ext
    apply Units.ext
    change g.val (h.val (x i)) / _ = _ * (h.val (x i) / _)
    rw [← μ _ g.property _ (hx _ h.property i), map_div₀]
    change _ = (g.val (x i) / _) * _
    have : g.val (x i) ≠ 0 := by simpa using nz i
    field_simp)
  rw [Nat.card_fun, Complex.card_rootsOfUnity] at d
  exact ⟨K,hK,d,fun g hg i => (div_eq_one_iff_eq (nz i)).mp
    (congrArg (fun y => (y i).val.val) (F g hg))⟩

end Aut
end OAI.NumberTheory.RankCircuits.EC
