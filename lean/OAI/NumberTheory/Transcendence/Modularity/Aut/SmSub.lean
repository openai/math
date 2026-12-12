module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSmooth

/-!
# Subrepresentations, quotients and cyclic spans

* Extends `Subrepresentation` by a `CompleteLattice` instance.
* `π.Sub` is shorthand for `Subrepresentation π.ρ`. Use `W : π.Sub` (and `x : W.rep`,
  whose carrier is `W.toSubmodule`) for easier dot notation.

-/

@[expose] public section
noncomputable section

open Function

namespace Subrepresentation

variable {R G V : Type*} [Semiring R] [Monoid G] [AddCommMonoid V]
  [Module R V] {ρ : Representation R G V}
  {W W' : Subrepresentation ρ} {x y : V} {ι : Sort*}

theorem mem_toSubmodule : x ∈ W.toSubmodule ↔ x ∈ W := Iff.rfl

theorem apply_mem (W : Subrepresentation ρ) (g : G) (hx : x ∈ W) : ρ g x ∈ W :=
  W.apply_mem_toSubmodule g hx

theorem zero_mem (W : Subrepresentation ρ) : (0 : V) ∈ W :=
  W.toSubmodule.zero_mem

theorem add_mem (W : Subrepresentation ρ) (hx : x ∈ W) (hy : y ∈ W) : x + y ∈ W :=
  W.toSubmodule.add_mem hx hy

theorem smul_mem (W : Subrepresentation ρ) (a : R) (hx : x ∈ W) : a • x ∈ W :=
  W.toSubmodule.smul_mem a hx

@[simp] theorem mem_top : x ∈ (⊤ : Subrepresentation ρ) := True.intro
@[simp] theorem mem_bot : x ∈ (⊥ : Subrepresentation ρ) ↔ x = 0 := Iff.rfl
theorem mem_sup : x ∈ W ⊔ W' ↔ ∃ y ∈ W, ∃ z ∈ W', y + z = x := Submodule.mem_sup
theorem mem_inf : x ∈ W ⊓ W' ↔ x ∈ W ∧ x ∈ W' := Iff.rfl

instance latticeInfSet : InfSet (Subrepresentation ρ) where
  sInf S := ⟨⨅ W ∈ S, W.toSubmodule, by
    intro g x
    simp only [Submodule.mem_iInf]
    exact fun h W hW => W.apply_mem g (h W hW)⟩

instance latticeSupSet : SupSet (Subrepresentation ρ) where
  sSup S := ⟨⨆ W ∈ S, W.toSubmodule, by
    intro g x hx
    refine (iSup₂_le (a := (⨆ W ∈ S, W.toSubmodule).comap (ρ g)) ?_) hx
    exact fun W hW _ hy => (le_iSup₂ (f := fun A _ => A.toSubmodule) W hW) (W.apply_mem g hy)⟩

instance completeLattice : CompleteLattice (Subrepresentation ρ) :=
  toSubmodule_injective.completeLattice _ .rfl .rfl toSubmodule_sup toSubmodule_inf
    (fun _ => rfl) (fun _ => rfl) rfl rfl

@[simp] theorem toSubmodule_le : W.toSubmodule ≤ W'.toSubmodule ↔ W ≤ W' := Iff.rfl

@[simp] theorem toSubmodule_top : (⊤ : Subrepresentation ρ).toSubmodule = ⊤ := rfl
@[simp] theorem toSubmodule_bot : (⊥ : Subrepresentation ρ).toSubmodule = ⊥ := rfl

@[simp] theorem toSubmodule_eq_top : W.toSubmodule = ⊤ ↔ W = ⊤ :=
  toSubmodule_injective.eq_iff (b := ⊤)
@[simp] theorem toSubmodule_eq_bot : W.toSubmodule = ⊥ ↔ W = ⊥ :=
  toSubmodule_injective.eq_iff (b := ⊥)

@[simp] theorem toSubmodule_iSup (S : ι → Subrepresentation ρ) :
    (⨆ i, S i).toSubmodule = ⨆ i, (S i).toSubmodule := by
  change (⨆ W ∈ Set.range S, W.toSubmodule) = _
  exact iSup_range

@[simp] theorem toSubmodule_iInf (S : ι → Subrepresentation ρ) :
    (⨅ i, S i).toSubmodule = ⨅ i, (S i).toSubmodule := by
  change (⨅ W ∈ Set.range S, W.toSubmodule) = _
  exact iInf_range

theorem mem_iInf {S : ι → Subrepresentation ρ} :
    x ∈ ⨅ i, S i ↔ ∀ i, x ∈ S i := by
  simp only [← mem_toSubmodule, toSubmodule_iInf, Submodule.mem_iInf]

@[elab_as_elim] theorem iSup_induction {S : ι → Subrepresentation ρ}
    {motive : ∀ x, x ∈ (⨆ i, S i) → Prop}
    (mem : ∀ i y (hy : y ∈ S i), motive y ((le_iSup S i) hy))
    (zero : motive 0 (zero_mem _))
    (add : ∀ y z hy hz, motive y hy → motive z hz → motive (y + z) (add_mem _ hy hz))
    {x} (hx : x ∈ ⨆ i, S i) : motive x hx := by
  have e {v} : v ∈ (⨆ i, (S i).toSubmodule) ↔ v ∈ (⨆ i, S i) := by
    rw [← toSubmodule_iSup, mem_toSubmodule]
  exact Submodule.iSup_induction' (motive := fun v h => motive v (e.mp h)) _ mem zero
    (fun y z _ _ => add y z _ _) (e.mpr hx)

theorem isCompl_iff : IsCompl W W' ↔ IsCompl W.toSubmodule W'.toSubmodule := by
  simp only [_root_.isCompl_iff, disjoint_iff, codisjoint_iff, ← toSubmodule_inf, ← toSubmodule_sup,
    toSubmodule_eq_bot, toSubmodule_eq_top]

end Subrepresentation

namespace Rep

variable {R G H : Type*} [Group G] [Group H]

section

variable [CommRing R] {π : Rep R G} {σ : Rep R G} {τ : Rep R G}

abbrev Sub (π : Rep R G) := Subrepresentation π.ρ

namespace Sub

variable (W : π.Sub)

/-- Representation associated to a subrepresentation. -/
abbrev rep : Rep R G := .of W.toRepresentation

theorem rep_ρ (g : G) (x : W.rep) : (W.rep.ρ g x : π) = π.ρ g x := rfl

def subtype : W.rep.Hom' π :=
  hom _ _ W.toSubmodule.subtype (fun _ _ => rfl)

@[simp] theorem subtype_apply (x : W.rep) : W.subtype x = (x : π) := rfl

theorem subtype_injective : Injective W.subtype := Subtype.val_injective

theorem mem_Fixed {K : Subgroup G} {x : W.rep} :
    x ∈ W.rep.Fixed K ↔ (x : π) ∈ π.Fixed K :=
  (W.subtype.mem_Fixed_iff W.subtype_injective).symm

theorem nontrivial_iff : Nontrivial W.rep ↔ W ≠ ⊥ :=
  Submodule.nontrivial_iff_ne_bot.trans (not_congr W.toSubmodule_eq_bot)

theorem subsingleton_iff : Subsingleton W.rep ↔ W = ⊥ := by
  rw [← not_nontrivial_iff_subsingleton, nontrivial_iff, not_ne_iff]

def inclusion {W W' : π.Sub} (h : W ≤ W') : W.rep.Hom' W'.rep :=
  hom _ _ (Submodule.inclusion (W.toSubmodule_le.mpr h)) (fun _ _ => rfl)

@[simp] theorem inclusion_apply {W W' : π.Sub} (h : W ≤ W') (x : W.rep) :
    (inclusion h x : π) = x := rfl

theorem inclusion_injective {W W' : π.Sub} (h : W ≤ W') : Injective (inclusion h) :=
  Submodule.inclusion_injective (W.toSubmodule_le.mpr h)

/-- The quotient by the subrepresentation. -/
abbrev quot : Rep R G :=
  .of (π.ρ.quotient W.toSubmodule fun g _ hx => W.apply_mem g hx)

def mkQ : π.Hom' W.quot :=
  hom _ _ W.toSubmodule.mkQ (fun _ _ => rfl)

theorem mkQ_surjective : Surjective W.mkQ := W.toSubmodule.mkQ_surjective

@[simp] theorem mkQ_eq_zero (x : π) : W.mkQ x = 0 ↔ x ∈ W :=
  (Submodule.Quotient.mk_eq_zero W.toSubmodule).trans W.mem_toSubmodule

end Sub

namespace Hom'

variable (f : π.Hom' σ)

abbrev range' : σ.Sub := f.range
abbrev ker' : π.Sub := f.ker

theorem mem_range' (y : σ) : y ∈ f.range' ↔ ∃ x, f x = y := Iff.rfl
theorem mem_ker' (x : π) : x ∈ f.ker' ↔ f x = 0 := Iff.rfl

theorem range'_toSubmodule : f.range'.toSubmodule = LinearMap.range f.toLinearMap := rfl
theorem ker'_toSubmodule : f.ker'.toSubmodule = LinearMap.ker f.toLinearMap := rfl
theorem range'_eq_top : f.range' = ⊤ ↔ Surjective f := by
  rw [← f.range'.toSubmodule_eq_top, range'_toSubmodule, LinearMap.range_eq_top]
  rfl
theorem ker'_eq_bot : f.ker' = ⊥ ↔ Injective f := by
  rw [← f.ker'.toSubmodule_eq_bot, ker'_toSubmodule, LinearMap.ker_eq_bot]
  rfl

theorem range'_le {S : σ.Sub} : f.range' ≤ S ↔ ∀ x, f x ∈ S := by
  refine ⟨fun h x => h ⟨x, rfl⟩, ?_⟩
  rintro h _ ⟨x, rfl⟩
  exact h x

theorem range'_eq_bot : f.range' = ⊥ ↔ f = 0 := by
  rw [← le_bot_iff, range'_le, eq_zero_iff]
  exact forall_congr' fun _ => Subrepresentation.mem_bot

theorem ker'_eq_top : f.ker' = ⊤ ↔ f = 0 := by
  rw [← top_le_iff, eq_zero_iff]
  exact ⟨fun h _ => h Subrepresentation.mem_top, fun h x _ => h x⟩

def codRestrict (S : σ.Sub) (h : ∀ x, f x ∈ S) : π.Hom' S.rep :=
  hom _ _ (f.toLinearMap.codRestrict S.toSubmodule h)
    (fun g x => Subtype.ext (f.map_ρ g x))

@[simp] theorem codRestrict_apply (S : σ.Sub) (h) (x) : (f.codRestrict S h x : σ) = f x := rfl

def rangeRestrict : π.Hom' f.range'.rep := f.codRestrict _ (fun x => ⟨x, rfl⟩)

@[simp] theorem rangeRestrict_apply (x) : (f.rangeRestrict x : σ) = f x := rfl

theorem rangeRestrict_surjective : Surjective f.rangeRestrict := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

def equivRange (h : Injective f) : π.Equiv' f.range'.rep :=
  f.rangeRestrict.ofBijective'
    ⟨fun _ _ e => h (congrArg Subtype.val e), f.rangeRestrict_surjective⟩

@[simp] theorem equivRange_apply (h) (x) : (f.equivRange h x : σ) = f x := rfl

def restrict {W : π.Sub} {S : σ.Sub} (h : ∀ x ∈ W, f x ∈ S) : W.rep.Hom' S.rep :=
  (f.comp' W.subtype).codRestrict _ (fun x => h _ x.2)

@[simp] theorem restrict_apply {W : π.Sub} {S : σ.Sub} (h : ∀ x ∈ W, f x ∈ S) (x) :
    (f.restrict h x : σ) = f x := rfl

end Hom'

namespace Sub

variable (W : π.Sub)

theorem range'_subtype : W.subtype.range' = W :=
  Subrepresentation.toSubmodule_injective W.toSubmodule.range_subtype

theorem ker'_mkQ : W.mkQ.ker' = W :=
  SetLike.ext fun x => W.mkQ_eq_zero x

def liftQ (f : π.Hom' σ) (h : W ≤ f.ker') : W.quot.Hom' σ :=
  hom _ _ (W.toSubmodule.liftQ f.toLinearMap h) fun g x => by
    obtain ⟨x, rfl⟩ := W.mkQ_surjective x
    rw [← W.mkQ.map_ρ]
    exact f.map_ρ ..

@[simp] theorem liftQ_apply (f : π.Hom' σ) (h) (x) : W.liftQ f h (W.mkQ x) = f x := rfl

def map (f : π.Hom' σ) : σ.Sub where
  toSubmodule := W.toSubmodule.map f.toLinearMap
  apply_mem_toSubmodule g := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, W.apply_mem g hx, f.map_ρ g x⟩

theorem mem_map {f : π.Hom' σ} {y} : y ∈ W.map f ↔ ∃ x ∈ W, f x = y := Iff.rfl

def comap (f : σ.Hom' π) : σ.Sub where
  toSubmodule := W.toSubmodule.comap f.toLinearMap
  apply_mem_toSubmodule g x hx := by
    change f (σ.ρ g x) ∈ W
    rw [f.map_ρ]
    exact W.apply_mem g hx

theorem mem_comap {f : σ.Hom' π} {x} : x ∈ W.comap f ↔ f x ∈ W := Iff.rfl

theorem map_le_iff_le_comap {f : π.Hom' σ} {W : π.Sub} {S : σ.Sub} :
    W.map f ≤ S ↔ W ≤ S.comap f :=
  Submodule.map_le_iff_le_comap (f := f.toLinearMap)

theorem gc_map_comap (f : π.Hom' σ) : GaloisConnection (fun W => map W f) (fun S => comap S f) :=
  fun _ _ => map_le_iff_le_comap

theorem map_top (f : π.Hom' σ) : map ⊤ f = f.range' :=
  Subrepresentation.toSubmodule_injective (LinearMap.range_eq_map _).symm

theorem comap_bot (f : π.Hom' σ) : comap ⊥ f = f.ker' := rfl

def pull (i : H →* G) : (π.pull i).Sub where
  toSubmodule := W.toSubmodule
  apply_mem_toSubmodule g _ hx := W.apply_mem (i g) hx

def twist (χ : G →* R) : (π.twist χ).Sub where
  toSubmodule := W.toSubmodule
  apply_mem_toSubmodule g _ hx := W.smul_mem (χ g) (W.apply_mem g hx)

end Sub

def subPullIso (π : Rep R G) {i : H →* G} (hi : Surjective i) :
    π.Sub ≃o (π.pull i).Sub where
  toFun W := W.pull i
  invFun S := ⟨S.toSubmodule, fun g _ hx => by
    obtain ⟨a, rfl⟩ := hi g
    exact S.apply_mem a hx⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

def subTwistIso (π : Rep R G) (χ : G →* R) :
    π.Sub ≃o (π.twist χ).Sub where
  toFun W := W.twist χ
  invFun S := ⟨S.toSubmodule, fun g x hx => by
    have h : χ g⁻¹ • χ g • π.ρ g x ∈ S := S.smul_mem _ (S.apply_mem g hx)
    rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at h
    exact h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-! ## Cyclic subrepresentation -/

def cyclic (π : Rep R G) (x : π) : π.Sub where
  toSubmodule := Submodule.span R (Set.range fun g => π.ρ g x)
  apply_mem_toSubmodule g := by
    have : Submodule.span R (Set.range fun g => π.ρ g x) ≤
        (Submodule.span R (Set.range fun g => π.ρ g x)).comap (π.ρ g) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      exact Submodule.subset_span ⟨g * a, by beta_reduce; rw [map_mul]; rfl⟩
    exact fun _ hx => this hx

theorem cyclic_toSubmodule (π : Rep R G) (x : π) :
    (π.cyclic x).toSubmodule = Submodule.span R (Set.range fun g => π.ρ g x) := rfl

@[simp] theorem mem_cyclic (π : Rep R G) (x : π) : x ∈ π.cyclic x :=
  Submodule.subset_span ⟨1, by beta_reduce; rw [map_one]; rfl⟩

theorem cyclic_le {W : π.Sub} {x : π} : π.cyclic x ≤ W ↔ x ∈ W := by
  refine ⟨fun h => h (π.mem_cyclic x), fun hx => ?_⟩
  rw [← Subrepresentation.toSubmodule_le, cyclic_toSubmodule, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact W.apply_mem g hx

theorem cyclic_eq_bot {x : π} : π.cyclic x = ⊥ ↔ x = 0 := by
  rw [← le_bot_iff, cyclic_le, Subrepresentation.mem_bot]

theorem mem_cyclic_iff {x y : π} :
    y ∈ π.cyclic x ↔ ∃ (s : Finset G) (c : G → R), ∑ g ∈ s, c g • π.ρ g x = y := by
  rw [← Subrepresentation.mem_toSubmodule, cyclic_toSubmodule]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
    exact ⟨c.support, c, hc⟩
  · rintro ⟨s, c, rfl⟩
    exact Submodule.sum_mem _ fun g _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

theorem map_cyclic (f : π.Hom' σ) (x : π) :
    (π.cyclic x).map f = σ.cyclic (f x) := by
  apply eq_of_forall_ge_iff
  intro S
  rw [Sub.map_le_iff_le_comap, cyclic_le, cyclic_le, Sub.mem_comap]

theorem iSup_cyclic (π : Rep R G) : (⨆ x, π.cyclic x) = ⊤ :=
  top_unique fun x _ => (le_iSup π.cyclic x) (π.mem_cyclic x)

theorem Hom'.eq_zero_of_cyclic (f : π.Hom' σ) {x : π} (hx : π.cyclic x = ⊤)
    (h : f x = 0) : f = 0 :=
  f.ker'_eq_top.mp (top_unique (hx ▸ cyclic_le.mpr h))

section

variable {ι : Type*} [DecidableEq ι] (P : ι → Rep R G) (f : ∀ i, (P i).Hom' π)

theorem range'_dsumLift :
    (dsumLift P f).range' = ⨆ i, (f i).range' := by
  apply eq_of_forall_ge_iff
  intro S
  simp only [iSup_le_iff, Hom'.range'_le]
  constructor
  · intro h i x
    rw [← dsumLift_In P f]
    exact h _
  · intro h x
    induction x using dsum_induction with
    | zero => rw [map_zero]; exact S.zero_mem
    | add _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | single i x => rw [dsumLift_In]; exact h i x

theorem surjective_dsumLift_iff :
    Surjective (dsumLift P f) ↔ (⨆ i, (f i).range') = ⊤ := by
  rw [← Hom'.range'_eq_top, range'_dsumLift]

theorem iSup_range'_dsumIn : (⨆ i, (dsumIn P i).range') = ⊤ := by
  rw [← top_le_iff]
  intro x h; clear h
  induction x using dsum_induction with
  | zero => exact Subrepresentation.zero_mem _
  | add _ _ hx hy => exact Subrepresentation.add_mem _ hx hy
  | single i x => exact (le_iSup (fun j => (dsumIn P j).range') i) ⟨x, rfl⟩

end

/-! ## Group algebra -/

open scoped MonoidAlgebra

abbrev asModuleHom (π : Rep R G) (σ : Rep R G) :
    π.Hom' σ ≃ₗ[R] π.ρ.asModule →ₗ[R[G]] σ.ρ.asModule :=
  Representation.IntertwiningMap.equivLinearMapAsModule _ _

theorem Hom'.map_asAlgebraHom (f : π.Hom' σ) (a : R[G]) (x : π) :
    f (π.ρ.asAlgebraHom a x) = σ.ρ.asAlgebraHom a (f x) :=
  (π.asModuleHom σ f).map_smul a x

theorem Equiv'.map_asAlgebraHom (e : π.Equiv' σ) (a : R[G]) (x : π) :
    e (π.ρ.asAlgebraHom a x) = σ.ρ.asAlgebraHom a (e x) :=
  e.hom'.map_asAlgebraHom a x

theorem Sub.asAlgebraHom_mem (W : π.Sub) (a : R[G]) {x : π} (hx : x ∈ W) :
    π.ρ.asAlgebraHom a x ∈ W :=
  W.asSubmodule.smul_mem a hx

theorem asAlgebraHom_pull (π : Rep R G) (i : H →* G) (a : R[H]) :
    (π.pull i).ρ.asAlgebraHom a = π.ρ.asAlgebraHom (a.mapDomain i) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih ih' => simp [ih, ih', MonoidAlgebra.mapDomain_add]
  | single => rw [MonoidAlgebra.mapDomain_single, Representation.asAlgebraHom_single,
      Representation.asAlgebraHom_single, pull_ρ]

theorem mem_cyclic_iff_exists {x y : π} :
    y ∈ π.cyclic x ↔ ∃ a : R[G], π.ρ.asAlgebraHom a x = y := by
  constructor
  · rw [mem_cyclic_iff]
    rintro ⟨s, c, rfl⟩
    exact ⟨∑ g ∈ s, MonoidAlgebra.single g (c g), by
      simp [LinearMap.sum_apply, Representation.asAlgebraHom_single]⟩
  · rintro ⟨a, rfl⟩
    exact (π.cyclic x).asAlgebraHom_mem a (π.mem_cyclic x)

/-! ## Smoothness -/

variable [TopologicalSpace G]

theorem IsSmooth.sub (hp : π.IsSmooth) (W : π.Sub) : W.rep.IsSmooth :=
  hp.of_injective W.subtype W.subtype_injective

theorem IsSmooth.quot (hp : π.IsSmooth) (W : π.Sub) : W.quot.IsSmooth :=
  hp.of_surjective W.mkQ W.mkQ_surjective

theorem IsAdm.sub [IsNoetherianRing R] (hp : π.IsAdm) (W : π.Sub) : W.rep.IsAdm :=
  hp.of_injective W.subtype W.subtype_injective

variable [IsTopologicalGroup G]

theorem IsSmooth.finite_cyclic [CompactSpace G] (hp : π.IsSmooth) (x : π) :
    Module.Finite R (π.cyclic x).rep :=
  Module.Finite.iff_fg.mpr (Submodule.fg_def.mpr ⟨_, hp.finite_orbit x, rfl⟩)

end

variable [Field R] [CharZero R] {π : Rep R G} [TopologicalSpace G] [IsTopologicalGroup G]

theorem IsSmooth.avg_mem_sub (hp : π.IsSmooth) (W : π.Sub) {K : Subgroup G}
    (hK : IsCompact (K : Set G)) {x : π} (hx : x ∈ W) :
    π.avg K x ∈ W :=
  hp.avg_in_submodule hK W.toSubmodule fun g _ => W.apply_mem g hx

theorem IsAdm.quot [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (hp : π.IsAdm) (W : π.Sub) : W.quot.IsAdm :=
  hp.of_surjective W.mkQ W.mkQ_surjective

end Rep
