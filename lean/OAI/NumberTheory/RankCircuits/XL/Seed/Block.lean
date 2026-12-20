module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Hum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter

variable {G : Type} [Group G] {π : GQ →* G} {H : Subgroup G}

structure Cant (H : Subgroup G) where
  val : G → Phase
  mul {g h : G} : g ∈ H → h ∈ H → val (g*h) = val g + val h

namespace Cant
variable (ν : Cant H)

instance : Zero (Cant H) := ⟨⟨fun _ ↦ 0,fun _ _ ↦ (add_zero _).symm⟩⟩

@[simp] lemma zero_val (g) : (0 : Cant H).val g = 0 := rfl

@[simp] lemma one : ν.val 1 = 0 := by simpa using ν.mul (one_mem _) (one_mem _)

lemma inv {g} (hg : g ∈ H) : ν.val g⁻¹ = -ν.val g :=
  eq_neg_of_add_eq_zero_left (by rw [← ν.mul (H.inv_mem hg) hg,inv_mul_cancel,one])

lemma conjugate {g h} (hg : g ∈ H) (hh : h ∈ H) : ν.val (h⁻¹*g*h) = ν.val g := by
  rw [ν.mul (H.mul_mem (H.inv_mem hh) hg) hh, ν.mul (H.inv_mem hh) hg,ν.inv hh]; abel

def ofHom (f : H →* Multiplicative Phase) : Cant H where
  val g := if hg : g ∈ H then (f ⟨g,hg⟩).toAdd else 0
  mul {g h} hg hh := by
    rw [dite_eq_left hg,dite_eq_left hh,dite_eq_left (H.mul_mem hg hh)]
    exact congrArg Multiplicative.toAdd (map_mul f ⟨g,hg⟩ ⟨h,hh⟩)

lemma ofHom_val (f : H →* Multiplicative Phase) (g : H) :
    (ofHom f).val g.val = (f g).toAdd := dite_eq_left g.prop

def pulse {A : Type*} [Zero A] (u : Phase → A) (g : G) : A :=
  if g ∈ H then u (ν.val g) else 0

lemma pulse_conj {A : Type*} [Zero A] (u : Phase → A) (g : G) {h} (hh : h ∈ H) :
    ν.pulse u (h⁻¹*g*h) = ν.pulse u g := by
  unfold pulse
  rw [H.mul_mem_cancel_right hh,H.mul_mem_cancel_left (H.inv_mem hh)]
  exact if_ctx_congr Iff.rfl (fun m ↦ by rw [ν.conjugate m hh]) (fun _ ↦ rfl)

end Cant

variable {x : G}

def Junior (π : GQ →* G) (H : Subgroup G) (x y : G) :=
  ∃ (g : GQ) (h : H), y = π g * x * h.val

lemma Junior.refl : Junior π H x x := ⟨1,1,by simp⟩

lemma Junior.symm {y} (h : Junior π H x y) : Junior π H y x :=
  let ⟨g,z,e⟩ := h
  ⟨g⁻¹,z⁻¹,by rw [map_inv,e,Subgroup.coe_inv]; group⟩

lemma Junior.trans {y z} (a : Junior π H x y) (b : Junior π H y z) : Junior π H x z :=
  let ⟨g,h,e⟩ := a; let ⟨u,v,f⟩ := b
  ⟨u*g,h*v,by rw [f,e,map_mul,Subgroup.coe_mul]; simp only [mul_assoc]⟩

def block [Fintype G] (π : GQ →* G) (H : Subgroup G) (x : G) :=
  Finset.univ.filter (Junior π H x)

lemma block_all [Fintype G] (surj : Function.Surjective π) : block π H x = Finset.univ := by
  refine Finset.filter_true_of_mem (fun y _ ↦ ?_)
  obtain ⟨g,e⟩ := surj (y*x⁻¹)
  exact ⟨g,1,by simp [e]⟩

variable {K : Type} [Field K]

def Room (π : GQ →* G) (H : Subgroup G) (x : G) (a : Emb K) :=
  ∀ g, g ∈ a.den ↔ x⁻¹ * π g * x ∈ H

lemma room (π : GQ →* G) (lc : IsLocallyConstant π) (H : Subgroup G) (x : G) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (a : Emb K), Room π H x a := by
  let f : GQ →* G := {
    toFun g := x⁻¹ * π g * x
    map_one' := by simp
    map_mul' _ _ := by rw [map_mul]; group }
  obtain ⟨K,i,n,a,e⟩ := Emb.nest (H.comap f)
    (lc {y | x⁻¹ * y * x ∈ H})
  exact ⟨K,i,n,a,fun _ ↦ by rw [e]; rfl⟩

namespace Room
variable {a : Emb K} (h : Room π H x a)
include h

lemma shift (t : GQ) : Room π H (π t * x) (t • a) := by
  intro g
  rw [a.den_smul,h _,map_mul,map_mul,map_inv,mul_inv_rev]
  simp only [mul_assoc]

variable [NumberField K]

lemma night (darkness : ∀ y, y⁻¹ * π conjInf * y ∉ H) : IsTotallyComplex K := by
  rw [dark]
  intro b fix
  obtain ⟨t,rfl⟩ := a.trans b
  exact darkness _ ((h.shift t _).mp fix)

lemma hum (lc : IsLocallyConstant π) (ν : Cant H) :
    ∃ χ : Hum K, ∀ g ∈ a.den, χ.val a g = ν.val (x⁻¹ * π g * x) := by
  apply Hum.extend
  · intro g hg u hu
    rw [← ν.mul ((h _).mp hg) ((h _).mp hu), map_mul]
    congr 1; group
  · filter_upwards [(lc {π 1}).eventually_mem (Set.mem_preimage.mpr (Set.mem_singleton (π 1)))] with g e _
    change π g = π 1 at e
    simp [e]

lemma pure {p} (g : ∀ u ∈ inertia p, π (loc p u) = 1)
    (ν : Cant H) {χ : Hum K}
    (hev : ∀ u ∈ a.den, χ.val a u = ν.val (x⁻¹ * π u * x)) :
    χ.Pure p := by
  intro u m b
  obtain ⟨t,rfl⟩ := a.trans b
  rw [χ.hush_smul]
  have e : x⁻¹ * π (t⁻¹ * loc p u * t) * x = 1 := by simp [g u m]
  have k := (h _).mpr (e.symm ▸ one_mem _)
  exact ⟨k,by rw [hev _ k,e,ν.one]⟩

lemma sum [Fintype G] {A : Type*} [AddCommMonoid A] (ν : Cant H) (u : Phase → A)
    {χ : Hum K} (ev : ∀ g ∈ a.den, χ.val a g = ν.val (x⁻¹ * π g * x))
    (g : GQ) :
    ∑ y ∈ block π H x, ν.pulse u (y⁻¹ * π g * y) =
      Nat.card H • ∑ b : Emb K, if g ∈ b.den then u (χ.val b g) else 0 := by
  choose t e using a.trans
  let z (b : Emb K) := π (t b) * x
  have coset (b) (w : GQ) : (z b)⁻¹ * (π w * x) ∈ H ↔ w • a = b := by
    have : (z b)⁻¹ * (π w * x) = x⁻¹ * π ((t b)⁻¹ * w) * x := by
      unfold z; rw [map_mul,map_inv]; group
    rw [this, ← h]
    change _ • a = a ↔ _
    rw [mul_smul, inv_smul_eq_iff,e]
  symm
  rw [Finset.smul_sum,Nat.card_eq_fintype_card]
  have ecard (v : A) : Fintype.card H • v = ∑ _ : H, v := by simp
  simp_rw [ecard, ← Fintype.sum_prod_type']
  apply Finset.sum_bij (fun s _ ↦ z s.1 * s.2.val)
  · exact fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, _,rfl⟩
  · rintro ⟨b,v⟩ _ ⟨c,w⟩ _ (eq : z b * v.val = z c * w.val)
    have m : (z b)⁻¹ * z c ∈ H := by
      rw [← H.mul_mem_cancel_right w.prop,mul_assoc, ← eq,inv_mul_cancel_left]
      exact v.prop
    have bc := (coset b (t c)).mp m
    rw [e] at bc
    subst c
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel eq))
  · intro y m
    obtain ⟨_,w,v,rfl⟩ := Finset.mem_filter.mp m
    exact ⟨⟨w • a, ⟨_,H.mul_mem ((coset (w • a) w).mpr rfl) v.prop⟩⟩,Finset.mem_univ _,
      by dsimp only; group⟩
  · rintro ⟨b,v⟩ _
    dsimp only
    rw [show (z b * v.val)⁻¹ * π g * (z b * v.val) =
      v.val⁻¹ * ((z b)⁻¹ * π g * z b) * v.val by group, ν.pulse_conj _ _ v.prop,Cant.pulse]
    have iff : g ∈ b.den ↔ _ := (e b) ▸ h.shift (t b) g
    apply if_ctx_congr iff _ (fun _ ↦ rfl)
    intro m
    have m' := (h.shift (t b) g).mpr m
    have eval := χ.move _ m'
    rw [ev _ ((a.den_smul ..).mp m'),map_mul,map_mul,map_inv,e] at eval
    rw [eval]
    unfold z
    rw [mul_inv_rev]; simp only [mul_assoc]

end Room

lemma Cant.spin (g : G) (z : Phase) (h : addOrderOf z = orderOf g) :
    ∃ ν : Cant (Subgroup.zpowers g),
      Set.InjOn ν.val (Subgroup.zpowers g : Set G) ∧
      ∀ n : ℤ, ν.val (g^n) = n • z := by
  let v (x : G) : Phase := if m : x ∈ Subgroup.zpowers g then m.choose • z else 0
  have iff (m n : ℤ) : m • z = n • z ↔ g ^ m = g ^ n := by
    rw [zsmul_eq_zsmul_iff_modEq,zpow_eq_zpow_iff_modEq,h]
  have e (m : ℤ) : v (g ^ m) = m • z := by
    have mem : g^m ∈ Subgroup.zpowers g := ⟨m,rfl⟩
    unfold v; rw [dite_eq_left mem]
    exact (iff ..).mpr mem.choose_spec
  have vm : ∀ x ∈ Subgroup.zpowers g, ∀ y ∈ Subgroup.zpowers g, v (x*y) = v x + v y := by
    rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩
    rw [← zpow_add,e,e,e,add_smul]
  refine ⟨⟨v,fun a b ↦ vm _ a _ b⟩,?_,e⟩
  rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩ (u : v (g^m) = v (g^n))
  rw [e,e] at u
  exact (iff ..).mp u
