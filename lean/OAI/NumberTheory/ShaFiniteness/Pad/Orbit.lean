module

public import OAI.NumberTheory.ShaFiniteness.Pad.North

/-!
# Absolute inertia orbits

We use the finite coset space of embeddings under absolute inertia.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes}

section
variable (K : Amb) (e : Pad p)

/-- Base change to the unramified field. -/
def loc : Amb := K ⊔ ur e

/-- Stabilizer on K. -/
def stab : Subgroup (inertia e) := (fixer K).subgroupOf _

/-- Orbit under inertia. -/
abbrev Orbit := inertia e ⧸ stab K e

def mk {e : Pad p} (g : inertia e) : Orbit K e := g

/-- Ramification index. -/
def idx : ℕ := (stab K e).index

end

variable {K L : Amb} {e : Pad p}


instance [NumberField K] : (stab K e).FiniteIndex :=
  Subgroup.instFiniteIndex_subgroupOf _ _

scoped instance [NumberField K] : Fintype (Orbit K e) :=
  Fintype.ofFinite _

lemma le_loc : K ≤ loc K e := le_sup_left
lemma ur_le_loc : ur e ≤ loc K e := le_sup_right

lemma mem_loc {x : ℂ} :
    x ∈ loc K e ↔ ∀ g : inertia e, g ∈ stab K e → g.val x = x := by
  rw [mem_iff_fixed]
  exact ⟨fun h g hg => h _ (fixes_sup.mpr ⟨hg,g.property⟩),
    fun h g hg => h ⟨g,(fixes_sup.mp hg).2⟩ (fixes_sup.mp hg).1⟩

lemma loc_mono (h : K ≤ L) : loc K e ≤ loc L e :=
  sup_le_sup_right h _

lemma stab_anti (h : K ≤ L) : stab L e ≤ stab K e :=
  fun _ hg => fixer_le.mpr h hg

lemma mk_surjective : Function.Surjective (mk K (e := e)) :=
  QuotientGroup.mk_surjective

lemma mk_out (a : Orbit K e) : mk K a.out = a :=
  Quotient.out_eq a

scoped instance : One (Orbit K e) := ⟨mk K 1⟩

lemma mk_one : mk K (1 : inertia e) = 1 := rfl

lemma mk_eq {g h : inertia e} :
    mk K g = mk K h ↔ g⁻¹ * h ∈ stab K e :=
  QuotientGroup.eq

lemma mk_eq_one {g : inertia e} : mk K g = 1 ↔ g ∈ stab K e := by
  rw [eq_comm, ← mk_one, mk_eq, inv_one, one_mul]

lemma smul_mk (g h : inertia e) : g • mk K h = mk K (g * h) := rfl

def rep (a : Orbit K e) : AutC := a.out.val

lemma rep_mk (g : inertia e) {x : ℂ} (hx : x ∈ loc K e) :
    rep (mk K g) x = g.val x := by
  have h := mem_loc.mp hx _ (mk_eq.mp (mk_out (mk K g)))
  exact (rep (mk K g)).eq_symm_apply.mp h.symm

lemma rep_one {x : ℂ} (hx : x ∈ loc K e) : rep (1 : Orbit K e) x = x :=
  rep_mk 1 hx

lemma rep_smul (g : inertia e) (a : Orbit K e) {x : ℂ} (hx : x ∈ loc K e) :
    rep (g • a) x = g.val (rep a x) := by
  obtain ⟨h,rfl⟩ := mk_surjective a
  rw [smul_mk, rep_mk _ hx, rep_mk _ hx]; rfl

def emb (a : Orbit K e) : FinEmb K p :=
  padRes K ((rep a).trans e)

lemma emb_one : emb (1 : Orbit K e) = padRes K e :=
  RingHom.ext fun x => congrArg e (rep_one (le_loc x.property))

lemma emb_mk (g : inertia e) (x : K) :
    emb (mk K g) x = e (g.val x) :=
  congrArg e (rep_mk g (le_loc x.property))

lemma emb_injective : Function.Injective (emb (K := K) (e := e)) := by
  intro a b h
  rw [← mk_out a, ← mk_out b, mk_eq]
  change a.out.val⁻¹ * b.out.val ∈ fixer K
  exact mem_fixer_iff.mpr fun x hx => e.injective (DFunLike.congr_fun h ⟨x,hx⟩)


variable [NumberField K]

lemma card_orbit : Fintype.card (Orbit K e) = idx K e :=
  Nat.card_eq_fintype_card.symm

lemma idx_pos : 0 < idx K e := by
  rw [← card_orbit]; exact Fintype.card_pos

lemma loc_le : loc K e ≤ padAlg e :=
  sup_le ((le_alg K).trans (alg_le_padAlg e)) (ur_le e)

lemma rep_mem (a : Orbit K e) {x : ℂ} (hx : x ∈ loc K e) : rep a x ∈ padAlg e :=
  (fixes_padQ_of_inertia a.out.property).map_mem_padAlg (loc_le hx)

lemma rep_norm (a : Orbit K e) {x : ℂ} (hx : x ∈ loc K e) :
    ‖e (rep a x)‖ = ‖e x‖ :=
  (fixes_padQ_of_inertia a.out.property).pad_norm (loc_le hx)

lemma emb_mem (a : Orbit K e) : emb a ∈ cluster (padRes K e) := by
  refine mem_cluster.mpr fun x => ?_
  change ‖e (rep a x) - e x‖ < 1
  rw [← map_sub]
  exact residue a.out.property (loc_le (le_loc (x : K).property))
    (finEmb_norm_le_one (padRes K e) x)

end OAI.NumberTheory.ShaFiniteness.Ram
