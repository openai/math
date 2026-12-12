module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GAd
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalAPI
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmTest

/-! # Local operators on adelic representations

Convenient aliases at `Module.End R π`. In particular:

* `opT`, `opS`, `opU` etc. are local (in a single-coordinate algebra);
* naturality for additive maps, pointwise;
* `opT` commute pairwise on the whole representation;
* preserve levels (including columns of a test).

Locality via an algebra over the coefficient ring; no smoothness needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)

namespace GLAd

variable {R S : Type*} [CommRing R] [CommRing S] (π : Rep R GLAd)

abbrev opU (q : Primes) : Module.End R π :=
  GLq.U (π.pull (single q))

abbrev opT (q : Primes) : Module.End R π :=
  GLq.T (π.pull (single q))

abbrev opS (q : Primes) : Module.End R π :=
  GLq.S (π.pull (single q))

abbrev opW (q : Primes) : Module.End R π :=
  π.ρ (single q (GLq.W q))

abbrev opTr (q : Primes) : Module.End R π :=
  GLq.trI (π.pull (single q))

section

variable (q : Primes)

theorem opU_def :
    opU π q = ∑ j : Fin q.val, π.ρ (single q (GLq.n q j.val * GLq.a q (GLq.πq q))) := rfl

theorem opT_def :
    opT π q = opU π q + π.ρ (single q (GLq.d q (GLq.πq q))) := rfl

theorem opS_def :
    opS π q = π.ρ (single q (GLq.z q (GLq.πq q))) := rfl

theorem opTr_def :
    opTr π q = 1 + ∑ j : Fin q.val, π.ρ (single q (GLq.n q j.val * GLq.w q)) := rfl

/-! ## Additive naturality

Pointwise: one only needs to check the compatibility on translates
of the given vector. -/

variable (σ : Rep S GLAd) {F : Type*} [FunLike F π σ] [AddMonoidHomClass F π σ]
  (f : F) (x : π)
  (h : ∀ g, f (π.ρ (single q g) x) = σ.ρ (single q g) (f x))

include h

theorem map_opU : f (opU π q x) = opU σ q (f x) := by
  simp only [opU_def, LinearMap.sum_apply, map_sum, h]

theorem map_opT : f (opT π q x) = opT σ q (f x) := by
  simp only [opT_def, LinearMap.add_apply, map_add, h, map_opU _ _ _ _ _ h]

omit [AddMonoidHomClass F π σ] in
theorem map_opS : f (opS π q x) = opS σ q (f x) := h _

theorem map_opTr : f (opTr π q x) = opTr σ q (f x) := by
  simp only [opTr_def, LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, h]
  rfl

end

/-! ## Locality and commutation -/

/-- Subalgebra of single-coordinate operators. -/
@[no_expose] def localAlg (q : Primes) : Subalgebra R (Module.End R π) :=
  Algebra.adjoin R (Set.range fun g => π.ρ (single q g))

theorem local_single (q g) : π.ρ (single q g) ∈ localAlg π q :=
  Algebra.subset_adjoin ⟨_, rfl⟩

theorem local_opU (q) : opU π q ∈ localAlg π q :=
  (localAlg π q).sum_mem fun _ _ => local_single π q _

theorem local_opT (q) : opT π q ∈ localAlg π q :=
  (localAlg π q).add_mem (local_opU π q) (local_single π q _)

theorem local_opS (q) : opS π q ∈ localAlg π q := local_single π q _

theorem local_opW (q) : opW π q ∈ localAlg π q := local_single π q _

theorem local_opTr (q) : opTr π q ∈ localAlg π q :=
  (localAlg π q).add_mem (one_mem _) ((localAlg π q).sum_mem fun _ _ => local_single π q _)

variable {q r : Primes}

theorem commute_local_of {a b : Module.End R π} (ha : a ∈ localAlg π q)
    (h : ∀ g, Commute (π.ρ (single q g)) b) :
    Commute a b :=
  (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha
    (by rintro _ ⟨g, rfl⟩; exact (h g).symm)).symm

theorem localAlg_eq (q) :
    localAlg π q = Algebra.adjoin R (Set.range fun g => π.ρ (single q g)) := by
  unfold localAlg; exact Eq.refl _

theorem local_span (q) :
    (localAlg π q).toSubmodule = Submodule.span R (Set.range fun g => π.ρ (single q g)) := by
  rw [localAlg_eq, Algebra.adjoin_eq_span]
  let f := (π.pull (single q)).ρ
  change Submodule.span R
    (Submonoid.closure (MonoidHom.mrange f : Set (Module.End R π)) : Set (Module.End R π)) = _
  rw [Submonoid.closure_eq]
  rfl

theorem local_mem {a : Module.End R π} (ha : a ∈ localAlg π q)
    {M : Submodule R π} {x : π} (h : ∀ g, π.ρ (single q g) x ∈ M) :
    a x ∈ M := by
  change a ∈ (localAlg π q).toSubmodule at ha
  rw [local_span] at ha
  induction ha using Submodule.span_induction with
  | mem _ h' => obtain ⟨_, rfl⟩ := h'; exact h _
  | zero => exact M.zero_mem
  | add _ _ _ _ x y => exact M.add_mem x y
  | smul _ _ _ x => exact M.smul_mem _ x

theorem commute_single {g : GLq q} {x : GLAd} (h : Commute g (x q)) :
    Commute (single q g) x := by
  apply RestrictedProduct.ext
  intro r
  by_cases e : r = q
  · subst r; simpa [single] using h.eq
  · simp [single, e]

theorem commute_local {a : Module.End R π} (ha : a ∈ localAlg π q)
    {g : GLAd} (hg : g q = 1) :
    Commute a (π.ρ g) :=
  commute_local_of _ ha fun _ => (commute_single (by rw [hg]; exact Commute.one_right _)).map _

theorem commute_local_local {a b : Module.End R π} (hne : q ≠ r)
    (ha : a ∈ localAlg π q) (hb : b ∈ localAlg π r) :
    Commute a b :=
  commute_local_of _ ha fun _ => (commute_local _ hb (Modularity.R.single_ne _ hne.symm _)).symm

theorem commute_opU (q) {g : GLAd} (hg : g q = 1) :
    Commute (opU π q) (π.ρ g) :=
  commute_local _ (local_opU π q) hg

theorem commute_opT (q) {g : GLAd} (hg : g q = 1) :
    Commute (opT π q) (π.ρ g) :=
  commute_local _ (local_opT π q) hg

theorem commute_opS (q) (g) :
    Commute (opS π q) (π.ρ g) :=
  (commute_single (x := g) (G2.z_comm (GLq.πq q) _)).map π.ρ

theorem commute_opT_opT (q r) : Commute (opT π q) (opT π r) := by
  rcases eq_or_ne q r with rfl | h
  · exact Commute.refl _
  exact commute_local_local _ h (local_opT π q) (local_opT π r)

theorem commute_local_opS {a : Module.End R π} (ha : a ∈ localAlg π q) (r) :
    Commute a (opS π r) :=
  commute_local_of _ ha fun _ => (commute_opS ..).symm

theorem commute_opT_opS (q r) : Commute (opT π q) (opS π r) :=
  commute_local_opS _ (local_opT π q) r

theorem commute_opS_opS (q r) : Commute (opS π q) (opS π r) :=
  commute_local_opS _ (local_opS π q) r

/-! ## Levels -/

/-- Local fixed-vector submodule, typed in π. -/
abbrev fixedAt {q : Primes} (J : Subgroup (GLq q)) : Submodule R π :=
  (π.pull (single q)).Fixed J

theorem mem_fixedAt {J : Subgroup (GLq q)} {v : π} :
    v ∈ fixedAt π J ↔ ∀ g ∈ J, π.ρ (single q g) v = v :=
  Rep.mem_Fixed _

theorem fixed_le_fixedAt {J : Subgroup (GLq q)} {H : Subgroup GLAd}
    (h : ∀ g ∈ J, single q g ∈ H) :
    π.Fixed H ≤ fixedAt π J :=
  fun _ hv => (mem_fixedAt _).mpr fun g hg => π.mem_Fixed.mp hv _ (h g hg)

/-- A local operator preserving a local level. -/
structure IsLevelOp (J : Subgroup (GLq q)) (a : Module.End R π) : Prop where
  mem : a ∈ localAlg π q
  fixed {v} : v ∈ fixedAt π J → a v ∈ fixedAt π J

variable {π} {J : Subgroup (GLq q)} {a : Module.End R π} {v : π}

theorem IsLevelOp.comm (ha : IsLevelOp π J a) (hv : v ∈ fixedAt π J)
    {g : GLAd} (hg : g q ∈ J) :
    a (π.ρ g v) = π.ρ g (a v) := by
  let h := g * (single q (g q))⁻¹
  have hh : h q = 1 := by simp [h, single]
  rw [show π.ρ g = π.ρ h * π.ρ (single q (g q)) by rw [← map_mul]; simp [h]]

  rw [Module.End.mul_apply, Module.End.mul_apply, (mem_fixedAt _).mp hv _ hg,
    (mem_fixedAt _).mp (ha.fixed hv) _ hg]
  exact LinearMap.congr_fun (commute_local _ ha.mem hh).eq v

theorem IsLevelOp.global {H : Subgroup GLAd} (ha : IsLevelOp π J a)
    (h : ∀ g ∈ J, single q g ∈ H) (h' : ∀ g ∈ H, g q ∈ J)
    (hv : v ∈ π.Fixed H) :
    a v ∈ π.Fixed H := by
  refine π.mem_Fixed.mpr fun g hg => ?_
  rw [← ha.comm (fixed_le_fixedAt _ h hv) (h' g hg), π.mem_Fixed.mp hv _ hg]

theorem opS_comm_ρ (π : Rep R GLAd) (q) (g) (x) :
    opS π q (π.ρ g x) = π.ρ g (opS π q x) :=
  LinearMap.congr_fun (commute_opS _ _ _).eq _

theorem opS_mem (q : Primes) {H : Subgroup GLAd} (hv : v ∈ π.Fixed H) :
    opS π q v ∈ π.Fixed H := by
  refine π.mem_Fixed.mpr fun g hg => ?_
  rw [← opS_comm_ρ, π.mem_Fixed.mp hv _ hg]

theorem single_mem_Kp_of_ndvd {N : ℕ} (h : ¬ q.val ∣ N) (g) (hg : g ∈ GLq.K q) :
    single q g ∈ Kp N := by
  simpa [Nat.factorization_eq_zero_of_not_dvd h]

section

variable {B : Type} [CommRing B] (π : Rep.{0} B GLAd) [GLq.Hecke]

theorem level_opU (q) {n} (hn : 0 < n) :
    IsLevelOp π (GLq.K1 q n) (opU π q) :=
  ⟨local_opU π q, fun h => GLq.Hecke.U_mem hn h⟩

theorem level_opT (q) : IsLevelOp π (GLq.K q) (opT π q) :=
  ⟨local_opT π q, fun h => GLq.Hecke.T_mem h⟩

theorem level_opW (q) : IsLevelOp π (GLq.I q) (opW π q) :=
  ⟨local_opW π q, fun h => GLq.Hecke.W_mem h⟩

theorem level_opTr (q) : IsLevelOp π (GLq.I q) (opTr π q) :=
  ⟨local_opTr π q, fun h =>
    (π.pull (single q)).Fixed_anti (GLq.K0_le ..) (GLq.Hecke.trI_mem h)⟩

variable {π} {H : Subgroup GLAd} {x : π}

theorem opT_comm_ρ_of_fixed (hx : x ∈ fixedAt π (GLq.K q)) {g} (hg : g q ∈ GLq.K q) :
    opT π q (π.ρ g x) = π.ρ g (opT π q x) :=
  (level_opT _ _).comm hx hg

theorem opT_mem (hK : H ≤ K) (h : ∀ g ∈ GLq.K q, single q g ∈ H)
    (hx : x ∈ π.Fixed H) :
    opT π q x ∈ π.Fixed H :=
  (level_opT _ _).global h (fun _ hg => (mem_K _).mp (hK hg) q) hx

theorem opT_mem_Kp {N : ℕ} (h : ¬ q.val ∣ N) (hx : x ∈ π.Fixed (Kp N)) :
    opT π q x ∈ π.Fixed (Kp N) :=
  opT_mem (Kp_le _) (single_mem_Kp_of_ndvd h) hx

end

end GLAd

/-! ## Operators on test columns -/

namespace Test.AreColumns

open GLAd

variable {R : Type} [CommRing R]
  {π : Rep R GLAd} {t : Test R GLAd} {v : t.IX → π}
  {q : Primes} {J : Subgroup (GLq q)}

theorem fixedAt (hv : t.AreColumns π v)
    (h : ∀ g ∈ J, single q g ∈ t.ker) (j) :
    v j ∈ GLAd.fixedAt π J := by
  obtain ⟨f, rfl⟩ := (t.areColumns_iff _).mp hv
  exact fixed_le_fixedAt _ h (t.hom_mem_fixed f _)

theorem map_op (hv : t.AreColumns π v) {a : Module.End R π}
    (h : ∀ g : t.H, ∀ j, a (π.ρ g (v j)) = π.ρ g (a (v j))) :
    t.AreColumns π (a ∘ v) := by
  intro g j
  simpa only [Function.comp_apply, ← h, map_sum, map_smul] using congrArg a (hv g j)

theorem opS (hv : t.AreColumns π v) (q) : t.AreColumns π (GLAd.opS π q ∘ v) :=
  hv.map_op fun _ _ => opS_comm_ρ ..

theorem level_op (hv : t.AreColumns π v) {a : Module.End R π}
    (ha : IsLevelOp π J a)
    (h : ∀ g ∈ J, single q g ∈ t.ker) (h' : ∀ g ∈ t.H, g q ∈ J) :
    t.AreColumns π (a ∘ v) :=
  hv.map_op fun g j => ha.comm (hv.fixedAt h j) (h' g g.prop)

theorem opT [GLq.Hecke] {P : Rep.{0} R GLAd} {w : t.IX → P}
    (hv : t.AreColumns P w)
    (ht : t.H ≤ K) (h : ∀ g ∈ GLq.K q, single q g ∈ t.ker) :
    t.AreColumns P (GLAd.opT P q ∘ w) :=
  hv.level_op (level_opT _ _) h fun _ hg => (mem_K _).mp (ht hg) q

end Test.AreColumns

end OAI.NumberTheory.Transcendence.Modularity
