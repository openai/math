module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mass
public import OAI.NumberTheory.Langlands.LatticeModifications.Modify
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The modular lattice over a perfect field -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lat
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p n : ℕ} [Fact p.Prime] {K : Type}
  [Field K] [ZeroCast K p] [PerfectRing K p]

local notation "W" => WittVector p K
local notation "π" => WittVector.constantCoeff (p := p) (R := K)
local notation "T" => Lat p n K

lemma cut {L : T} {N : Sub p n K} (h : N < L.sub) :
    ∃ M, Down 1 L M ∧ N ≤ M.sub := by
  have := WittVector.isLocalRing p K
  let m := IsLocalRing.maximalIdeal W
  let S := N ⊔ m • L.sub
  have hS : ¬ L.sub ≤ S := fun hle =>
    h.not_ge (Submodule.le_of_le_smul_of_le_jacobson_bot
      (Module.Finite.iff_fg.mp L.rank.finite)
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) hle)
  have hp : (p:W) ∈ m := by
    intro hu
    have := (hu.map π).ne_zero
    rw [map_natCast] at this
    exact this (ZeroCast.eq_zero K p)
  have hs : ∀ ⦃x⦄, x ∈ L.sub → (p:W) • x ∈ S :=
    fun _ hx => Submodule.mem_sup_right (Submodule.smul_mem_smul hp hx)
  have hlt : stepKernel π L.sub S < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    refine hS (fun x hx => (change_mem_stepKernel_iff (leg_p p K) hs ⟨x,hx⟩).mp ?_)
    rw [he]; trivial
  obtain ⟨f,hf,hf'⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  have hle : stepKernel π L.sub S ≤ f.ker := Submodule.map_le_iff_le_comap.mp hf'.le
  let q : QuotientPoint K L.Red 1 :=
    ⟨f.ker,(HasRank.self K).equiv
      (f.quotKerEquivOfSurjective (LinearMap.surjective_of_ne_zero hf)).symm⟩
  refine ⟨L.modify q,down_modify q,?_⟩
  intro x hx
  exact (mem_modify q (⟨x,h.le hx⟩ : L.sub)).mpr
    (hle (change_mem_stepKernel (Submodule.mem_sup_left hx)))

lemma strictMono_mass : StrictMono (mass : T → ℤ) := by
  intro A B lt
  obtain ⟨C,h,k⟩ := cut (L := B) (N := A.sub) lt
  exact (mass_mono (show A ≤ C from k)).trans_lt
    (sub_pos.mp ((h.mass).symm ▸ Int.natCast_pos.mpr Nat.zero_lt_one))

/-- Any submodule between lattices is a lattice. -/
lemma between {A B : T} {N : Sub p n K} (h : A.sub ≤ N) (k : N ≤ B.sub) :
    ∃ C : T, C.sub = N := by
  rcases k.eq_or_lt with r|r
  · exact ⟨B,r.symm⟩
  · obtain ⟨C,hd,hc⟩ := cut r
    have h1 := hd.mass
    have h2 := mass_mono (show A ≤ C from h.trans hc)
    exact between (B := C) h hc
termination_by (B.mass-A.mass).toNat

lemma clear_ghost (a : Ghost p K) :
    ∃ (m : ℕ) (b : W), (p:Ghost p K)^m * a = algebraMap W _ b := by
  obtain ⟨a,rfl⟩ := (Ghost.field_bijective K).surjective a
  obtain ⟨⟨b,c⟩,h⟩ := IsLocalization.surj (Submonoid.powers (p:W)) a
  change a * algebraMap _ _ c.val = algebraMap _ _ b at h
  obtain ⟨m,e⟩ := c.property
  rw [← e, map_pow,map_natCast] at h
  refine ⟨m,b,?_⟩
  rw [IsScalarTower.algebraMap_apply _ (Laurent p K) _ b,← h,map_mul,map_pow,map_natCast,mul_comm]

lemma eventually_mem (L : T) (v : Vec p n K) :
    ∃ m : ℕ, v ∈ (shrinkBy (-(m:ℤ)) L).sub := by
  refine L.isBC.inductionOn (motive := fun v => ∃ m : ℕ, v ∈ (shrinkBy (-(m:ℤ)) L).sub)
    v ?_ ?_ ?_
  · intro v; refine ⟨0,?_⟩
    rw [Nat.cast_zero,neg_zero,shrinkBy_zero]; exact v.2
  · rintro x y ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨i+j, add_mem (shrinkBy_anti L (by omega) hi) (shrinkBy_anti L (by omega) hj)⟩
  · rintro a v ⟨i,hi⟩
    obtain ⟨m,b,e⟩ := clear_ghost a
    refine ⟨m+i,?_⟩
    rw [Nat.cast_add, neg_add,shrinkBy_add,mem_shrink,neg_neg,scale_nat]
    rw [← IsScalarTower.algebraMap_smul (Ghost p K),map_pow,map_natCast,
      ← smul_assoc,smul_eq_mul,e,IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ b hi

lemma eventually_ge (L : T) (N : Sub p n K) (hN : N.FG) :
    ∃ m : ℕ, N ≤ (shrinkBy (-(m:ℤ)) L).sub := by
  induction N, hN using Submodule.fg_induction with
  | singleton v => simpa only [Submodule.span_singleton_le_iff_mem] using L.eventually_mem v
  | sup A B _ _ ih jh =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := jh
    exact ⟨i+j, sup_le (hi.trans (shrinkBy_anti L (by omega)))
      (hj.trans (shrinkBy_anti L (by omega)))⟩

lemma eventually_le (L M : T) : ∃ m : ℕ, shrinkBy m L ≤ M := by
  simp only [shrinkBy_le_iff]
  exact M.eventually_ge L.sub (Module.Finite.iff_fg.mp L.rank.finite)

lemma commens (A B : T) : Commens A B := by
  obtain ⟨i,hi⟩ := A.eventually_le B
  obtain ⟨j,hj⟩ := B.eventually_le A
  exact ⟨i+j, (shrinkBy_anti A (by omega : (i:ℤ) ≤ ((i+j:ℕ):ℤ))).trans hi,
    (shrinkBy_anti B (by omega : (j:ℤ) ≤ ((i+j:ℕ):ℤ))).trans hj⟩

lemma exists_sup (A B : T) : ∃ C : T, C.sub = A.sub ⊔ B.sub := by
  obtain ⟨i,hi⟩ := B.eventually_le A
  have hl : A ≤ shrinkBy (-(i:ℤ)) A :=
    (shrinkBy_zero A).symm.le.trans (shrinkBy_anti A (by omega))
  exact between (A := A) (B := shrinkBy (-(i:ℤ)) A) le_sup_left
    (sup_le hl ((shrinkBy_le_iff ..).mp hi))

lemma exists_inf (A B : T) : ∃ C : T, C.sub = A.sub ⊓ B.sub := by
  obtain ⟨i,hi⟩ := A.eventually_le B
  have hl : shrinkBy i A ≤ A :=
    (shrinkBy_anti A (by omega : (0:ℤ) ≤ i)).trans (shrinkBy_zero A).le
  exact between (A := shrinkBy i A) (B := A) (le_inf hl hi) inf_le_left

instance : Max T := ⟨fun A B => (exists_sup A B).choose⟩
instance : Min T := ⟨fun A B => (exists_inf A B).choose⟩

@[simp] lemma sub_sup (A B : T) : (A ⊔ B).sub = A.sub ⊔ B.sub := (exists_sup A B).choose_spec
@[simp] lemma sub_inf (A B : T) : (A ⊓ B).sub = A.sub ⊓ B.sub := (exists_inf A B).choose_spec

instance : Lattice T :=
  sub_injective.lattice sub Iff.rfl Iff.rfl sub_sup sub_inf

instance : IsModularLattice T where
  sup_inf_le_assoc_of_le {x} y {z} h := by
    simp only [le_def,sub_inf,sub_sup]
    exact IsModularLattice.sup_inf_le_assoc_of_le _ h

lemma eq_of_le_mass {A B : T} (h : A ≤ B) (he : B.mass ≤ A.mass) : A = B :=
  h.eq_of_not_lt fun lt => he.not_gt (strictMono_mass lt)

lemma down_induction (P : T → T → Prop)
    (refl : ∀ A, P A A)
    (step : ∀ {A B C}, A ≤ B → Down 1 C B → P A B → P A C)
    {A B} (h : A ≤ B) : P A B := by
  rcases h.eq_or_lt with e|h
  · rw [e]; exact refl B
  · obtain ⟨C,d,a⟩ := cut (L := B) (N := A.sub) h
    have h1 := d.mass
    have h2 := mass_mono (show A ≤ C from a)
    exact step a d (down_induction P refl step a)
termination_by (B.mass-A.mass).toNat

lemma mass_le_on {A B : T} (h : A ≤ B) (m : T → ℤ)
    (hm : ∀ {C D}, A ≤ C → C < D → D ≤ B → m C < m D) :
    B.mass - A.mass ≤ m B - m A := by
  let P (C D : T) :=
    (∀ {x y}, C ≤ x → x < y → y ≤ D → m x < m y) → D.mass - C.mass ≤ m D - m C
  refine down_induction P (fun C _ => by simp) ?_ h hm
  intro C D E hCD d ih hp
  have le : D ≤ E := d.le
  have h1 := d.mass
  have h2 := ih (fun l lt k => hp l lt (k.trans le))
  have := hp hCD (lt_of_le_of_ne le (by rintro rfl; omega)) le_rfl
  omega

private lemma mass_le_inv {A B : T} (h : A ≤ B) (f g : T → T)
    (hf : Monotone f) (hg : ∀ {C}, A ≤ C → C ≤ B → g (f C) = C) :
    B.mass - A.mass ≤ (f B).mass - (f A).mass :=
  mass_le_on h (fun x => (f x).mass) (by
    intro C D a lt b
    apply strictMono_mass
    refine lt_of_le_of_ne (hf lt.le) fun e => lt.ne ?_
    rw [← hg a (lt.le.trans b), e, hg (a.trans lt.le) b])

lemma mass_modular (A B : T) :
    (A ⊓ B).mass + (A ⊔ B).mass = A.mass + B.mass := by
  have f := mass_le_inv (show A ⊓ B ≤ B from inf_le_right)
    (· ⊔ A) (· ⊓ B) (fun _ _ h => sup_le_sup_right h _)
    (fun h l => by rw [sup_inf_assoc_of_le _ l, sup_eq_left.mpr h])
  have g := mass_le_inv (show A ≤ A ⊔ B from le_sup_left)
    (· ⊓ B) (· ⊔ A) (fun _ _ h => inf_le_inf_right _ h)
    (fun h l => by rw [inf_sup_assoc_of_le _ h,sup_comm B,inf_eq_left.mpr l])
  rw [sup_comm B, sup_eq_right.mpr (show A ⊓ B ≤ A from inf_le_left)] at f
  rw [inf_eq_right.mpr le_sup_right] at g
  omega

/-- Length of [B,A] when B ≤ A. -/
def colength (A B : T) := (A.mass - B.mass).toNat

lemma colength_eq {A B : T} (h : B ≤ A) : (A.colength B : ℤ) = A.mass - B.mass :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (mass_mono h))

lemma Down.colength {A B : T} {r} (h : Down r A B) : A.colength B = r := by
  unfold Lat.colength
  rw [h.mass]; simp

lemma Down.shrink_le {K : Type} [CommRing K] [ZeroCast K p] [PerfectRing K p]
    {A B : Lat p n K} {r} (h : Down r A B) : shrinkBy 1 A ≤ B := by
  rw [Lat.shrink_le]
  exact fun x hx => (scale_one x).symm ▸ h.smul_mem hx

lemma down_of_le {A B : T} (h : B ≤ A) (h' : shrinkBy 1 A ≤ B) :
    Down (A.colength B) A B := by
  have := A.rank_red.finite
  let r := Module.finrank K (A.Quot B)
  have hd : Down r A B :=
    ⟨h, fun x hx => scale_one x ▸ (shrink_le ..).mp h' x hx, by
      change HasRank K (A.Quot B) r
      simpa using HasRank.of_basis (Module.finBasis K (A.Quot B))⟩
  rw [hd.colength]; exact hd

lemma down_iff {A B : T} {r} :
    Down r A B ↔ B ≤ A ∧ shrinkBy 1 A ≤ B ∧ A.mass - B.mass = r := by
  refine ⟨fun h => ⟨h.le,h.shrink_le,h.mass⟩,fun ⟨h,h',e⟩ => ?_⟩
  simpa [colength,e] using down_of_le h h'

variable {K' : Type} [Field K'] [ZeroCast K' p] [PerfectRing K' p]

lemma map_sup (φ : K →+* K') (A B : T) :
    (A ⊔ B).map φ = A.map φ ⊔ B.map φ := by
  apply sub_injective
  apply eq_of_forall_ge_iff
  intro N
  rw [map_sub, sub_sup, sub_sup, map_sub, map_sub, spanMap_le,
    sup_le_iff,sup_le_iff,spanMap_le,spanMap_le]

lemma map_inf (φ : K →+* K') (A B : T) :
    (A ⊓ B).map φ = A.map φ ⊓ B.map φ := by
  apply eq_of_le_mass (le_inf (map_mono φ inf_le_left) (map_mono φ inf_le_right))
  have e := mass_modular (A.map φ) (B.map φ)
  rw [← map_sup, mass_map,mass_map,mass_map] at e
  rw [mass_map]; exact le_of_eq (add_right_cancel (e.trans (mass_modular A B).symm))

lemma map_le_map_iff {φ : K →+* K'} {A B : T} :
    A.map φ ≤ B.map φ ↔ A ≤ B := by
  refine ⟨fun h => inf_eq_left.mp (eq_of_le_mass inf_le_left ?_), fun h => map_mono φ h⟩
  rw [← mass_map φ A, ← mass_map φ (A ⊓ B), map_inf, inf_eq_left.mpr h]

end OAI.NumberTheory.Langlands.LatticeModifications.Lat
