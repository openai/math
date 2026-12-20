module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Noeth
public import Mathlib.RingTheory.Noetherian.Basic

/-! # Bridge to subrings, ideals and submodules -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K L M N I J P Q m : Span F} {x y z : F}

def Box.ring (r : Box R) : Subring F where
  carrier := R
  zero_mem' := zero_mem R
  add_mem' := add_mem
  neg_mem' := neg_mem
  one_mem' := r.one_mem
  mul_mem' := r.mul_mem

def Safe.field (s : Safe K) : Subfield F where
  __ := s.box.ring
  inv_mem' := s.inv

lemma Box.mem_ring (r : Box R) : x ∈ r.ring ↔ x ∈ R := Iff.rfl
lemma Safe.mem_field (s : Safe K) : x ∈ s.field ↔ x ∈ K := Iff.rfl

lemma Safe.subfield_field (s : Safe K) : subfield s.field = K :=
  Span.ext fun _ => mem_subfield

def Over.module (m : Over R M) (r : Box R) : Submodule r.ring F where
  carrier := M
  zero_mem' := zero_mem M
  add_mem' := add_mem
  smul_mem' x _ h := m.mul_mem x.prop h

def Pocket.ideal (p : Pocket R I) (r : Box R) : Ideal r.ring where
  carrier := {x | (x : F) ∈ I}
  zero_mem' := zero_mem I
  add_mem' := fun {x y} hx hy => show (x:F) + (y:F) ∈ I from add_mem hx hy
  smul_mem' x _ h := p.over.mul_mem x.prop h

lemma Over.mem_module (m : Over R M) (r : Box R) : x ∈ m.module r ↔ x ∈ M := Iff.rfl
lemma Pocket.mem_ideal (p : Pocket R I) (r : Box R) {x : r.ring} :
    x ∈ p.ideal r ↔ (x : F) ∈ I := Iff.rfl

lemma UnitAt.isUnit (u : UnitAt R x) (r : Box R) :
    IsUnit (⟨x,u.mem⟩ : r.ring) := by
  exact isUnit_iff_exists_inv.mpr ⟨⟨_,u.inv_mem⟩, Subtype.ext (mul_inv_cancel₀ u.ne)⟩

lemma Box.isUnit_iff (r : Box R) (x : r.ring) : IsUnit x ↔ UnitAt R (x : F) := by
  refine ⟨fun h => ?_, fun g => g.isUnit r⟩
  obtain ⟨y,e⟩ := isUnit_iff_exists_inv.mp h
  have : (x : F) * (y : F) = 1 := congrArg Subtype.val e
  silk [show (x : F) ∈ R from x.prop, show (y : F) ∈ R from y.prop]

namespace Box
variable (r : Box R)

def unpack (m : Submodule r.ring F) : Span F :=
  Span.ofPred (· ∈ m) m.zero_mem (fun _ _ => sub_mem)

lemma mem_unpack {m : Submodule r.ring F} : x ∈ r.unpack m ↔ x ∈ m := Span.mem_ofPred

lemma over_unpack (m : Submodule r.ring F) : Over R (r.unpack m) :=
  Span.mul_le.mpr fun _ _ h g =>
    r.mem_unpack.mpr (m.smul_mem (⟨_,h⟩ : r.ring) (r.mem_unpack.mp g))

lemma unpack_module (m : Over R M) : r.unpack (m.module r) = M :=
  Span.ext fun _ => r.mem_unpack

lemma module_unpack (m : Submodule r.ring F) : (r.over_unpack m).module r = m :=
  SetLike.ext fun _ => r.mem_unpack

variable {m n : Submodule r.ring F}

lemma unpack_le : r.unpack m ≤ r.unpack n ↔ m ≤ n :=
  ⟨fun h _ g => r.mem_unpack.mp (h (r.mem_unpack.mpr g)),
   fun h _ g => r.mem_unpack.mpr (h (r.mem_unpack.mp g))⟩

lemma unpack_injective : Function.Injective r.unpack := by
  intro m n e
  exact le_antisymm (r.unpack_le.mp e.le) (r.unpack_le.mp e.ge)

lemma unpack_sup (m n : Submodule r.ring F) :
    r.unpack (m ⊔ n) = r.unpack m + r.unpack n :=
  Span.ext fun _ => by simp only [mem_unpack, Submodule.mem_sup, Span.mem_add]

lemma unpack_inf (m n : Submodule r.ring F) :
    r.unpack (m ⊓ n) = r.unpack m ⊓ r.unpack n :=
  Span.ext fun _ => by simp [mem_unpack]

lemma unpack_bot : r.unpack ⊥ = 0 :=
  Span.ext fun _ => by simp [mem_unpack]

lemma unpack_span (s : Set F) :
    r.unpack (Submodule.span r.ring s) = R * hull s := by
  let m : Over R (R * hull s) := by silk
  refine le_antisymm ?_
    ((r.over_unpack _).hull_le fun _ h => r.mem_unpack.mpr (Submodule.subset_span h))
  rw [← r.unpack_module m, r.unpack_le, Submodule.span_le]
  intro x hx
  show x ∈ R * hull s
  silk [mem_hull hx]

lemma fg_unpack : FG R (r.unpack m) ↔ m.FG :=
  exists_congr fun _ => by rw [← r.unpack_span, r.unpack_injective.eq_iff]

lemma fg_module (h : Over R M) : (h.module r).FG ↔ FG R M := by
  rw [← r.fg_unpack, r.unpack_module]

lemma finite_module (h : Over R M) : Module.Finite r.ring (h.module r) ↔ FG R M :=
  Module.Finite.iff_fg.trans (r.fg_module h)

lemma noeth_unpack : Noeth R (r.unpack m) ↔ IsNoetherian r.ring m := by
  rw [isNoetherian_submodule]
  refine ⟨fun h n le => r.fg_unpack.mp (h.small (r.over_unpack n) (r.unpack_le.mpr le)),
    fun h => ⟨r.over_unpack m, fun _ n le => (r.fg_module n).mp (h _ (r.unpack_le.mp ?_))⟩⟩
  rwa [r.unpack_module]

lemma noetherian_module (h : Over R M) : IsNoetherian r.ring (h.module r) ↔ Noeth R M := by
  rw [← r.noeth_unpack, r.unpack_module]

lemma noetherian_ring : IsNoetherianRing r.ring ↔ Noeth R R :=
  r.noetherian_module r.over

lemma unpack_smul (p : Pocket R I) (m : Submodule r.ring F) :
    r.unpack (p.ideal r • m) = I * r.unpack m := by
  refine le_antisymm ?_ (Span.mul_le.mpr fun _ _ hx hy =>
    r.mem_unpack.mpr (Submodule.smul_mem_smul
      ((p.mem_ideal r (x := ⟨_,p.le hx⟩)).mpr hx) (r.mem_unpack.mp hy)))
  have g : Over R (I * r.unpack m) := by silk
  rw [← r.unpack_module g, r.unpack_le]
  exact Submodule.smul_le.mpr fun a ha y hy =>
    Span.mul_mem ((p.mem_ideal r).mp ha) (r.mem_unpack.mpr hy)

lemma unpack_pow_smul (p : Pocket R I) (m : Submodule r.ring F) (n : ℕ) :
    r.unpack (p.ideal r ^ n • m) = I ^ n * r.unpack m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, r.unpack_smul, ih, ← mul_assoc, ← pow_succ']

def unpackIdeal (i : Ideal r.ring) : Span F :=
  r.unpack (Submodule.map (Algebra.linearMap r.ring F) i)

variable {i j : Ideal r.ring}

lemma mem_unpackIdeal : x ∈ r.unpackIdeal i ↔ ∃ h : x ∈ R, (⟨x,h⟩ : r.ring) ∈ i := by
  rw [unpackIdeal, r.mem_unpack]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.prop,ha⟩
  · rintro ⟨h,g⟩
    exact ⟨⟨x,h⟩,g,rfl⟩

lemma coe_mem_unpackIdeal {x : r.ring} : (x : F) ∈ r.unpackIdeal i ↔ x ∈ i :=
  r.mem_unpackIdeal.trans ⟨fun ⟨_,g⟩ => g, fun g => ⟨x.prop,g⟩⟩

lemma pocket_unpackIdeal (i : Ideal r.ring) : Pocket R (r.unpackIdeal i) :=
  ⟨r.over_unpack _, fun _ h => by obtain ⟨hx,_⟩ := r.mem_unpackIdeal.mp h; exact hx⟩

lemma ideal_unpackIdeal (i : Ideal r.ring) : (r.pocket_unpackIdeal i).ideal r = i :=
  SetLike.ext fun _ => r.coe_mem_unpackIdeal

lemma unpackIdeal_ideal (p : Pocket R I) : r.unpackIdeal (p.ideal r) = I :=
  Span.ext fun _ => r.mem_unpackIdeal.trans ⟨fun ⟨_,g⟩ => g, fun g => ⟨p.le g,g⟩⟩

lemma unpackIdeal_le : r.unpackIdeal i ≤ r.unpackIdeal j ↔ i ≤ j :=
  ⟨fun h _ g => r.coe_mem_unpackIdeal.mp (h (r.coe_mem_unpackIdeal.mpr g)),
    fun h => r.unpack_le.mpr (Submodule.map_mono h)⟩

lemma ideal_le (p : Pocket R I) (q : Pocket R J) : p.ideal r ≤ q.ideal r ↔ I ≤ J := by
  rw [← r.unpackIdeal_le, r.unpackIdeal_ideal, r.unpackIdeal_ideal]

lemma ideal_top (p : Pocket R I) : p.ideal r = ⊤ ↔ 1 ≤ I := by
  rw [Ideal.eq_top_iff_one, Span.one_le]
  rfl

lemma fg_unpackIdeal : FG R (r.unpackIdeal i) ↔ i.FG :=
  r.fg_unpack.trans (Submodule.fg_map_iff _ Subtype.val_injective)

lemma fg_ideal (p : Pocket R I) : (p.ideal r).FG ↔ FG R I := by
  rw [← r.fg_unpackIdeal, r.unpackIdeal_ideal]

lemma prime_ideal (p : Pocket R I) : (p.ideal r).IsPrime ↔ PrimeAt R I := by
  rw [Ideal.isPrime_iff, ne_eq, r.ideal_top]
  exact ⟨fun ⟨n,h⟩ => ⟨r,p,n,fun x y a b => h (x := ⟨x,a⟩) (y := ⟨y,b⟩)⟩,
    fun g => ⟨g.proper, fun {x y} => g.prime x.prop y.prop⟩⟩

lemma maximal_ideal (p : Pocket R I) : (p.ideal r).IsMaximal ↔ MaxAt R I := by
  constructor
  · intro h
    refine ⟨r,p,mt (r.ideal_top p).mpr h.out.1, fun _ q le n => ?_⟩
    exact (r.ideal_le q p).mp ((h.eq_of_le (J := q.ideal r)
      (mt (r.ideal_top q).mp n) ((r.ideal_le p q).mpr le)).ge)
  · intro h
    refine Ideal.isMaximal_def.mpr ⟨mt (r.ideal_top p).mp h.proper, fun j => ?_⟩
    rw [← r.ideal_unpackIdeal j, lt_iff_le_not_ge, r.ideal_le, r.ideal_le, r.ideal_top]
    exact fun ⟨le,g⟩ => by_contra fun n => g (h.maximal (r.pocket_unpackIdeal _) le n)

end Box

end OAI.NumberTheory.RankCircuits.XL.Silk
