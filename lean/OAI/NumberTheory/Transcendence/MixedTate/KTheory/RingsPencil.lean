module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsExact
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The pencil exact sequence

Elementary projective-line input to homotopy invariance. Glue two modules on polynomial
charts along an overlap on which the parameter is invertible. Twist the gluing by a
power of the parameter and take sections, i.e. pairs that agree on the overlap. We prove:

* finiteness of sections;
* Čech H¹ vanishes in sufficiently positive twists;
* if H¹ vanishes in twist j, then the module on the first chart has a two-term
  resolution by the scalar extensions of the sections in twists j and j + 1.

This is the module-theoretic calculation. Gluing categories come later.
-/

open Polynomial

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory

noncomputable section

@[expose] public section

variable {R : Type} [CommRing R]
local notation "x" => (X : R[X])

namespace Horner

theorem fg_stage {M : Type} [AddCommGroup M] [Module R M]
    {U : ℕ → Submodule R M} (hu : Monotone U) (h : ∀ m : M, ∃ n, m ∈ U n)
    {F : Submodule R M} (fg : F.FG) : ∃ n, F ≤ U n := by
  rw [Submodule.fg_iff_compact,
    isCompactElement_iff_le_of_directed_sSup_le] at fg
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := fg (Set.range U) (Set.range_nonempty _)
    (directedOn_range.mpr hu.directed_le)
    (fun m _ => (Submodule.mem_iSup_of_directed U hu.directed_le).mpr (h m))
  exact ⟨n, hn⟩

/-! Horner induction in modules and lattices closed under division by X -/

variable {M : Type} [AddCommGroup M] [Module R M]
variable (t : M →ₗ[R] M) (F : Submodule R M)

def step : ℕ → Submodule R M
  | 0 => ⊥
  | n + 1 => F ⊔ (step n).map t

def reach : Submodule R M := ⨆ n, step t F n

theorem step_mono : Monotone (step t F) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact bot_le
  | succ n h => exact sup_le_sup_left (Submodule.map_mono h) _

theorem step_fg (hf : F.FG) (n : ℕ) : (step t F n).FG := by
  induction n with
  | zero => exact Submodule.fg_bot
  | succ _ h => exact hf.sup (h.map t)

variable {t F}

theorem mem_reach {m : M} : m ∈ reach t F ↔ ∃ n, m ∈ step t F n :=
  Submodule.mem_iSup_of_directed _ (step_mono t F).directed_le

theorem le_reach : F ≤ reach t F := fun _ h =>
  mem_reach.mpr ⟨1, Submodule.mem_sup_left h⟩

theorem reach_stable {m : M} (h : m ∈ reach t F) : t m ∈ reach t F := by
  obtain ⟨n, hn⟩ := mem_reach.mp h
  exact mem_reach.mpr ⟨n + 1, Submodule.mem_sup_right ⟨m, hn, rfl⟩⟩

theorem induction {P : M → Prop} (zero : P 0)
    (add : ∀ a ∈ F, ∀ m, P m → P (a + t m))
    {m : M} (h : m ∈ reach t F) : P m := by
  obtain ⟨n, hn⟩ := mem_reach.mp h
  clear h
  induction n generalizing m with
  | zero => rwa [show m = 0 from hn]
  | succ n ih =>
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hn
    exact add a ha b (ih hb)

variable [Module R[X] M] [IsScalarTower R R[X] M]

def theta : M →ₗ[R] M := x • LinearMap.id

@[simp] theorem theta_apply (m : M) : theta (R := R) m = x • m := rfl

def stableSubmodule (G : Submodule R M) (h : ∀ m ∈ G, x • m ∈ G) :
    Submodule R[X] M :=
  { G.toAddSubmonoid with
    smul_mem' := by
      intro p m hm
      change p • m ∈ G
      induction p using Polynomial.induction_on with
      | C a =>
        rw [← Polynomial.algebraMap_eq, IsScalarTower.algebraMap_smul]
        exact G.smul_mem a hm
      | add p q hp hq => rw [add_smul]; exact G.add_mem hp hq
      | monomial n a ha =>
        rw [pow_succ, ← mul_assoc, mul_comm _ X, mul_smul]
        exact h _ ha }

def hull (F : Submodule R M) : Submodule R[X] M :=
  stableSubmodule (reach theta F) fun _ => reach_stable

theorem mem_hull {m : M} : m ∈ hull F ↔ m ∈ reach theta F := Iff.rfl

theorem mem_hull_of_mem {m : M} (h : m ∈ F) : m ∈ hull F := le_reach h

variable [IsNoetherianRing R] [Module.Finite R[X] M]

theorem fg_ker : (LinearMap.ker (theta : M →ₗ[R] M)).FG := by
  let K := LinearMap.ker (theta : M →ₗ[R] M)
  let N := stableSubmodule K (by
    intro m h; rw [show x • m = 0 from h]; exact K.zero_mem)
  obtain ⟨s, hs, hs'⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian N)
  have h : Submodule.span R s ≤ K := by
    rw [Submodule.span_le]
    intro m hm
    change m ∈ N
    rw [← hs']
    exact Submodule.subset_span hm
  let P := stableSubmodule (Submodule.span R s) (by
    intro m hm
    rw [show x • m = 0 from h hm]
    exact Submodule.zero_mem _)
  have h' : N ≤ P := by
    rw [← hs', Submodule.span_le]
    exact fun m hm => show m ∈ Submodule.span R s from Submodule.subset_span hm
  change K.FG
  rw [← le_antisymm h h']
  exact Submodule.fg_span hs

theorem fg_comap (hF : F.FG) : (F.comap theta).FG :=
  Submodule.fg_of_fg_map_of_fg_inf_ker theta
    (hF.of_le (Submodule.map_comap_le ..))
    (fg_ker.of_le inf_le_right)

/-- Enlarge any finite R-submodule to a finite one closed under division by X.

Take finite R-submodule G generating M over R[X]. Since the single-step preimage
X⁻¹G is finite, it's contained in G + XG + ⋯ + XⁿG for large n; this immediately
implies that this sum is closed under division by X. -/
theorem lattice (fg : F.FG) :
    ∃ L : Submodule R M, L.FG ∧ F ≤ L ∧ ∀ m, x • m ∈ L → m ∈ L := by
  obtain ⟨s, hs, hs'⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := R[X]) (M := M))
  let G := F ⊔ Submodule.span R s
  have fg' : G.FG := fg.sup (Submodule.fg_span hs)
  have gen : ⊤ ≤ hull G := by
    rw [← hs', Submodule.span_le]
    exact fun _ h => mem_hull_of_mem (Submodule.mem_sup_right (Submodule.subset_span h))
  obtain ⟨n, hn⟩ := fg_stage (step_mono theta G)
    (fun m => mem_reach.mp (gen (show m ∈ _ from trivial))) (fg_comap fg')
  refine ⟨step theta G (n + 1), step_fg theta G fg' _, le_sup_left.trans le_sup_left, ?_⟩
  intro m hm
  change theta m ∈ step theta G (n + 1) at hm
  obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, e⟩ := Submodule.mem_sup.mp hm
  have : m - b ∈ G.comap theta := by
    rw [Submodule.mem_comap, map_sub, ← e, add_sub_cancel_right]
    exact ha
  apply step_mono theta G (Nat.le_succ n)
  exact (step theta G n).sub_mem_iff_left hb |>.mp (hn this)

end Horner

open Presented
open scoped Presented.Scalars

variable {S : Type} [CommRing S] [Algebra R S]

/-- X-chart maps into an overlap by localization. -/
structure Chart (u : Sˣ) {M : Presented R[X]} {E : Presented S} (a : M →ₗ[R] E) : Prop where
  map (m : M) : a (x • m) = u • a m
  surj (e : E) : ∃ (k : ℕ) (m : M), a m = u ^ k • e
  ker (m : M) : a m = 0 → ∃ k : ℕ, x ^ k • m = 0

namespace Chart

variable {u : Sˣ} {M N : Presented R[X]} {E : Presented S}
variable {a : M →ₗ[R] E} {b : N →ₗ[R] E}

theorem twist (ha : Chart u a) (v : Sˣ) : Chart u ((v : S) • a) where
  map m := by
    change v • a (x • m) = _
    rw [ha.map, smul_comm]
    rfl
  surj e := by
    obtain ⟨k, m, h⟩ := ha.surj (v⁻¹ • e)
    exact ⟨k, m, show v • a m = _ by rw [h, smul_comm, smul_inv_smul]⟩
  ker m h := ha.ker m ((smul_eq_zero_iff_eq v).mp h)

open Horner

/-- The intersection in the overlap, pulled back to M, is finite over R. -/
theorem bounded [IsNoetherianRing R] (ha : Chart u a) (hb : Chart u⁻¹ b) :
    ((LinearMap.range b).comap a).FG := by
  choose k g hg using fun i => ha.surj (b (N.gen i))
  obtain ⟨L, hL, sub, div⟩ := lattice
    (Submodule.fg_span (R := R) (Set.finite_range g))
  let t : E →ₗ[R] E := (↑(u⁻¹) : S) • LinearMap.id
  let W := reach t (L.map a)
  have down (e : E) : u • e ∈ W → e ∈ W := by
    intro h
    simpa only [inv_smul_smul] using
      (show u⁻¹ • (u • e) ∈ W from reach_stable h)
  have down_pow (e : E) (n : ℕ) : u ^ n • e ∈ W → e ∈ W := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul]; exact fun h => ih (down _ h)
  let B := stableSubmodule (W.comap b) (by
    intro n hn
    rw [Submodule.mem_comap, hb.map]
    exact reach_stable hn)
  have bgen (i) : N.gen i ∈ B := by
    apply down_pow _ (k i)
    exact le_reach ⟨g i, sub (Submodule.subset_span (Set.mem_range_self i)), hg i⟩
  have bin (n : N) : b n ∈ W := by
    obtain ⟨p, rfl⟩ := N.surjective_proj n
    change N.proj p ∈ B
    rw [N.proj_eq]
    exact B.sum_mem (fun i _ => B.smul_mem _ (bgen i))
  have ker (m : M) (h : a m = 0) : m ∈ L := by
    obtain ⟨n, hn⟩ := ha.ker m h
    clear h
    induction n generalizing m with
    | zero => rw [pow_zero, one_smul] at hn; rw [hn]; exact L.zero_mem
    | succ n ih => rw [pow_succ, mul_smul] at hn; exact div _ (ih _ hn)
  have pull (e : E) (he : e ∈ W) : ∀ m, a m = e → m ∈ L := by
    refine Horner.induction (P := fun e => ∀ m, a m = e → m ∈ L) ker ?_ he
    rintro _ ⟨m', hm', rfl⟩ n ih m h
    have : m - m' ∈ L := by
      apply div
      apply ih
      rw [ha.map, map_sub, h, add_sub_cancel_left]
      exact smul_inv_smul _ _
    exact (L.sub_mem_iff_left hm').mp this
  apply hL.of_le
  intro m hm
  obtain ⟨n, hn⟩ := hm
  exact pull _ (bin n) _ hn.symm

end Chart

/-- Two-chart glueing data for coherent modules on the projective line. -/
structure Patch (R : Type) [CommRing R] [Algebra R S] (u : Sˣ) where
  M : Presented R[X]
  N : Presented R[X]
  E : Presented S
  a : M →ₗ[R] E
  b : N →ₗ[R] E
  ha : Chart u a
  hb : Chart u⁻¹ b

namespace Patch

open Horner

variable {u : Sˣ} (p : Patch R u) (j : ℕ)

def right : p.N →ₗ[R] p.E := (↑(u ^ j) : S) • p.b

theorem right_apply (n : p.N) : p.right j n = u ^ j • p.b n := rfl

theorem right_chart : Chart u⁻¹ (p.right j) := p.hb.twist (u ^ j)

theorem right_succ (n : p.N) : p.right (j + 1) n = u • p.right j n := by
  rw [right_apply, right_apply, pow_succ', mul_smul]

theorem right_X (n : p.N) : p.right (j + 1) (x • n) = p.right j n := by
  rw [right_succ, (p.right_chart j).map, smul_inv_smul]

/-- Čech differential in twist j. -/
def cech : (p.M × p.N) →ₗ[R] p.E := p.a.coprod (-(p.right j))

theorem cech_apply (z : p.M × p.N) : p.cech j z = p.a z.1 - p.right j z.2 := by
  rw [sub_eq_add_neg]; rfl

def Good : Prop := Function.Surjective (p.cech j)

/-- Module of sections in twist j. -/
def Γ : Submodule R (p.M × p.N) := LinearMap.ker (p.cech j)

theorem mem_Γ {z : p.M × p.N} :
    z ∈ p.Γ j ↔ p.a z.1 = p.right j z.2 := by
  rw [Γ, LinearMap.mem_ker, cech_apply, sub_eq_zero]

theorem finite [IsNoetherianRing R] : Module.Finite R (p.Γ j) := by
  have hm := p.ha.bounded (p.right_chart j)
  have hn := (p.right_chart j).bounded (b := p.a) (by rw [inv_inv]; exact p.ha)
  refine Module.Finite.iff_fg.mpr ((hm.prod hn).of_le (fun z hz => ?_))
  rw [mem_Γ] at hz
  exact ⟨⟨z.2, hz.symm⟩, ⟨z.1, hz⟩⟩

instance [IsNoetherianRing R] : Module.FinitePresentation R (p.Γ j) :=
  (Module.finitePresentation_iff_finite ..).mpr (p.finite j)

def fst : p.Γ j →ₗ[R] p.M := (LinearMap.fst ..).comp (p.Γ j).subtype
def snd : p.Γ j →ₗ[R] p.N := (LinearMap.snd ..).comp (p.Γ j).subtype

theorem glue (z : p.Γ j) : p.a (p.fst j z) = p.right j (p.snd j z) :=
  (p.mem_Γ j).mp z.property

def mkΓ (m : p.M) (n : p.N) (h : p.a m = p.right j n) : p.Γ j :=
  ⟨(m, n), (p.mem_Γ j).mpr h⟩

variable {p j} in
theorem extΓ {y z : p.Γ j} (h : p.fst j y = p.fst j z) (k : p.snd j y = p.snd j z) :
    y = z :=
  Subtype.ext (Prod.ext h k)

def s : p.Γ j →ₗ[R] p.Γ (j + 1) :=
  ((p.fst j).prod (theta.comp (p.snd j))).codRestrict _ (by
    intro z
    rw [mem_Γ]
    change p.a (p.fst j z) = p.right (j + 1) (x • p.snd j z)
    rw [right_X, glue])

def t : p.Γ j →ₗ[R] p.Γ (j + 1) :=
  ((theta.comp (p.fst j)).prod (p.snd j)).codRestrict _ (by
    intro z
    rw [mem_Γ]
    change p.a (x • p.fst j z) = p.right (j + 1) (p.snd j z)
    rw [p.ha.map, right_succ, glue])

@[simp] theorem fst_s (z : p.Γ j) : p.fst (j + 1) (p.s j z) = p.fst j z := rfl
@[simp] theorem snd_s (z : p.Γ j) : p.snd (j + 1) (p.s j z) = x • p.snd j z := rfl
@[simp] theorem fst_t (z : p.Γ j) : p.fst (j + 1) (p.t j z) = x • p.fst j z := rfl
@[simp] theorem snd_t (z : p.Γ j) : p.snd (j + 1) (p.t j z) = p.snd j z := rfl

theorem fst_mono : Monotone (fun j => LinearMap.range (p.fst j)) := by
  apply monotone_nat_of_le_succ
  rintro j _ ⟨z, rfl⟩
  exact ⟨p.s j z, rfl⟩

theorem right_mono : Monotone (fun j => LinearMap.range (p.right j)) := by
  apply monotone_nat_of_le_succ
  rintro j _ ⟨n, rfl⟩
  exact ⟨_, p.right_X j n⟩

theorem exists_fst (m : p.M) : ∃ j, m ∈ LinearMap.range (p.fst j) := by
  obtain ⟨j, n, hn⟩ := p.hb.surj (p.a m)
  exact ⟨j, p.mkΓ j m n (by rw [right_apply, hn, inv_pow, smul_inv_smul]), rfl⟩

theorem good_mono : Monotone p.Good := by
  apply monotone_nat_of_le_succ
  intro j h e
  obtain ⟨⟨m, n⟩, rfl⟩ := h e
  exact ⟨(m, x • n), by simp [cech_apply, right_X]⟩

theorem good_of_fst
    (h : ∀ G : Submodule R[X] p.M, (∀ z, p.fst (j + 1) z ∈ G) → ⊤ ≤ G) :
    p.Good j := by
  let V := LinearMap.range (p.cech j)
  have va (m : p.M) : p.a m ∈ V := ⟨(m, 0), by simp [cech_apply]⟩
  have vb (n : p.N) : p.right j n ∈ V := ⟨(0, -n), by simp [cech_apply]⟩
  have down_a (m : p.M) : u⁻¹ • p.a m ∈ V := by
    let G := V.comap ((↑(u⁻¹) : S) • p.a)
    exact h (stableSubmodule G (fun d _ =>
      show u⁻¹ • p.a (x • d) ∈ V by rw [p.ha.map, inv_smul_smul]; exact va d))
      (fun z => show u⁻¹ • p.a (p.fst (j + 1) z) ∈ V by
        rw [glue, right_succ, inv_smul_smul]
        exact vb _) (show m ∈ _ from trivial)
  have down (e : p.E) (he : u • e ∈ V) : e ∈ V := by
    obtain ⟨z, hz⟩ := he
    rw [← inv_smul_smul u e, ← hz, cech_apply, smul_sub, ← (p.right_chart j).map]
    exact V.sub_mem (down_a _) (vb _)
  intro e
  obtain ⟨k, m, hk⟩ := p.ha.surj e
  change e ∈ V
  induction k generalizing e with
  | zero => rw [pow_zero, one_smul] at hk; rw [← hk]; exact va _
  | succ k ih => rw [pow_succ, mul_smul] at hk; exact down e (ih _ hk)

theorem exists_good : ∃ j, p.Good j := by
  obtain ⟨T, hT, hT'⟩ := Submodule.fg_def.mp
    (Module.Finite.fg_top (R := R[X]) (M := p.M))
  obtain ⟨j, hj⟩ := fg_stage p.fst_mono p.exists_fst (Submodule.fg_span hT)
  refine ⟨j, p.good_of_fst j ?_⟩
  intro G h
  rw [← hT', Submodule.span_le]
  intro m hm
  obtain ⟨z, rfl⟩ := p.fst_mono (Nat.le_succ j) (hj (Submodule.subset_span hm))
  exact h z

variable {p j}

theorem through_t (z : p.Γ (j + 1)) {m : p.M} (hz : p.fst (j + 1) z = x • m) :
    ∃ w, p.t j w = z ∧ p.fst j w = m := by
  refine ⟨p.mkΓ j m (p.snd (j + 1) z) ?_, extΓ hz.symm rfl, rfl⟩
  apply smul_left_cancel u
  rw [← p.ha.map, ← hz, glue, right_succ]

theorem Good.peel (h : p.Good j) (m : p.M) :
    ∃ z d, p.fst (j + 1) z = m - x • d := by
  obtain ⟨w, hw⟩ := h (u⁻¹ • p.a m)
  refine ⟨p.mkΓ (j + 1) (m - x • w.1) (-w.2) ?_, _, rfl⟩
  rw [map_sub, ← smul_inv_smul u (p.a m), ← hw, cech_apply, p.ha.map, smul_sub,
    map_neg, right_succ]
  abel

theorem Good.generate (h : p.Good j) (G : Submodule R[X] p.M)
    (hG : ∀ z, p.fst (j + 1) z ∈ G) : ⊤ ≤ G := by
  have aux (i : ℕ) (hi : j ≤ i) (z : p.Γ (i + 1)) : p.fst (i + 1) z ∈ G := by
    induction i, hi using Nat.le_induction with
    | base => exact hG _
    | succ i hi ih =>
      obtain ⟨z', d, hd⟩ := Good.peel (p.good_mono hi h) (p.fst _ z)
      have hz : p.fst _ (z - p.s _ z') = x • d := by
        rw [map_sub, fst_s, hd, sub_sub_cancel]
      obtain ⟨w, -, rfl⟩ := through_t _ hz
      exact (G.sub_mem_iff_left (G.smul_mem x (ih w))).mp (hd ▸ ih z')
  intro m _
  obtain ⟨k, hk⟩ := p.exists_fst m
  obtain ⟨z, rfl⟩ := p.fst_mono ((le_max_right j k).trans (Nat.le_succ _)) hk
  exact aux _ (le_max_left _ _) z

end Patch

/-! ### Polynomial extension -/

namespace Presented

variable (A : Presented R)

local notation "ι" => algebraMap R R[X]

omit [Algebra R S] in
theorem map_induction (φ : R →+* S) {P : A.map φ → Prop}
    (zero : P 0) (add : ∀ y z, P y → P z → P (y + z))
    (mul : ∀ s : S, ∀ y, P y → P (s • y))
    (unit : ∀ a, P (A.unit φ a)) (y : A.map φ) : P y := by
  obtain ⟨v, rfl⟩ := (A.map φ).surjective_proj y
  rw [proj_eq]
  exact Finset.sum_induction _ _ add zero (fun j _ => mul _ _ (by
    rw [← unit_gen]; exact unit _))

theorem polynomial_induction {P : A.map ι → Prop}
    (zero : P 0)
    (step : ∀ a y, P y → P (A.unit ι a + x • y)) (y : A.map ι) : P y := by
  let F := LinearMap.range (A.unitLinear R[X])
  refine Horner.induction (F := F) (t := Horner.theta) zero ?_ ?_
  · rintro _ ⟨a, rfl⟩
    exact step a
  · change y ∈ Horner.hull F
    exact A.map_induction ι (Horner.hull F).zero_mem (fun _ _ => (Horner.hull F).add_mem)
      (fun s _ => (Horner.hull F).smul_mem s)
      (fun a => Horner.mem_hull_of_mem (show A.unit ι a ∈ F from ⟨a, rfl⟩)) y

open scoped TensorProduct

private theorem tensor_cons_tail {a : A} {z : R[X] ⊗[R] A}
    (h : (1 : R[X]) ⊗ₜ[R] a + x • z = 0) : z = 0 := by
  let D : R[X] →ₗ[R] R[X] := {
    toFun := divX
    map_add' := fun _ _ => divX_add
    map_smul' := by
      intro r p
      simp [Algebra.smul_def, divX_C_mul] }
  have hd (p : R[X]) : D (x * p) = p := by
    ext n
    rw [show D _ = divX _ from rfl, coeff_divX, coeff_X_mul]
  have ht (w : R[X] ⊗[R] A) : D.rTensor A (x • w) = w := by
    induction w with
    | tmul p b => rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, smul_eq_mul, hd]
    | add _ _ ih jh => rw [smul_add, map_add, ih, jh]
  apply_fun D.rTensor A at h
  rwa [map_add, ht, LinearMap.rTensor_tmul, show D 1 = 0 from divX_one, TensorProduct.zero_tmul,
    zero_add, map_zero] at h

omit [Algebra R S] in
theorem unit_injective_of_split (φ : R →+* S) (ψ : S →+* R)
    (h : ψ.comp φ = RingHom.id _) : Function.Injective (A.unit φ) := by
  intro b c e
  have : A.unit (ψ.comp φ) b = A.unit (ψ.comp φ) c := by rw [unit_comp, unit_comp, e]
  rwa [h, unit_id, unit_id] at this

theorem polynomial_cons_zero {a : A} {y : A.map ι}
    (h : A.unit ι a + x • y = 0) : a = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    apply (A.tensorEquiv R[X]).symm.injective
    apply_fun (A.tensorEquiv R[X]).symm at h
    rw [map_add, tensorEquiv_symm_unit, map_smul, map_zero] at h
    rw [map_zero]
    exact A.tensor_cons_tail h
  refine ⟨A.unit_injective_of_split ι constantCoeff ?_ ?_, hy⟩
  · ext; simp
  · simpa [hy] using h

theorem polynomial_X_injective : Function.Injective (fun y : A.map ι => x • y) :=
  fun _ _ h => sub_eq_zero.mp
    (A.polynomial_cons_zero (a := 0) (by simp [smul_sub, h])).2

end Presented

/-! ### The pencil -/

namespace Patch

open CategoryTheory

variable {u : Sˣ} (p : Patch R u) (j : ℕ) [IsNoetherianRing R]
local notation "ι" => algebraMap R R[X]

def sections : Presented R := ofModule R (p.Γ j)

def identify : p.sections j ≃ₗ[R] p.Γ j := ofModuleEquiv ..

abbrev poly : Presented R[X] := (p.sections j).map ι

def coeffIn : p.Γ j →ₗ[R] p.poly j :=
  ((p.sections j).unitLinear R[X]).comp (p.identify j).symm.toLinearMap

theorem poly_induction {P : p.poly j → Prop}
    (zero : P 0)
    (step : ∀ z y, P y → P (p.coeffIn j z + x • y))
    (y : p.poly j) : P y :=
  (p.sections j).polynomial_induction zero
    (by
      intro a
      obtain ⟨z, rfl⟩ := (p.identify j).symm.surjective a
      exact step z) y

theorem poly_ext {W : Presented R[X]} {f g : p.poly j ⟶ W}
    (h : ∀ z, f.lin (p.coeffIn j z) = g.lin (p.coeffIn j z)) : f = g := by
  ext y
  induction y using p.poly_induction j with
  | zero => simp
  | step z y ih => simp [h, ih]

theorem coeffIn_zero {z : p.Γ j} {y : p.poly j}
    (h : p.coeffIn j z + x • y = 0) : z = 0 ∧ y = 0 := by
  obtain ⟨hz, hy⟩ := (p.sections j).polynomial_cons_zero h
  exact ⟨(p.identify j).symm.injective (hz.trans (map_zero _).symm), hy⟩

variable {W : Presented R[X]}

private def semi (f : p.Γ j →ₗ[R] W) : p.sections j →ₛₗ[ι] W where
  toFun y := f (p.identify j y)
  map_add' _ _ := by simp
  map_smul' _ _ := by rw [map_smul, map_smul]; rfl

@[no_expose] def polyLift (f : p.Γ j →ₗ[R] W) : p.poly j ⟶ W :=
  ofLinear ((p.sections j).extend ι (p.semi j f))

theorem polyLift_coeff (f : p.Γ j →ₗ[R] W) (z : p.Γ j) :
    (p.polyLift j f).lin (p.coeffIn j z) = f z :=
  ((p.sections j).extend_unit ι (p.semi j f) _).trans
    (congrArg f ((p.identify j).apply_symm_apply z))

def aug : p.poly j ⟶ p.M := p.polyLift j (p.fst j)

@[simp] theorem aug_coeff (z : p.Γ j) :
    (p.aug j).lin (p.coeffIn j z) = p.fst j z :=
  polyLift_coeff ..

def diff : p.poly j ⟶ p.poly (j + 1) :=
  p.polyLift j ((p.coeffIn _).comp (p.t j) - x • (p.coeffIn _).comp (p.s j))

@[simp] theorem diff_coeff (z : p.Γ j) :
    (p.diff j).lin (p.coeffIn j z) =
      p.coeffIn _ (p.t j z) - x • p.coeffIn _ (p.s j z) :=
  p.polyLift_coeff j ((p.coeffIn _).comp (p.t j) - x • (p.coeffIn _).comp (p.s j)) z

theorem diff_aug : p.diff j ≫ p.aug (j + 1) = 0 :=
  p.poly_ext j (by simp)

theorem aug_diff_zero (y : p.poly j) :
    (p.aug (j + 1)).lin ((p.diff j).lin y) = 0 := by
  rw [lin_lin, diff_aug]
  rfl

theorem injective_diff : Function.Injective (p.diff j).lin := by
  rw [injective_iff_map_eq_zero]
  intro y
  induction y using p.poly_induction j with
  | zero => exact fun _ => rfl
  | step z y ih =>
    intro h
    rw [map_add, diff_coeff, map_smul, sub_add_eq_add_sub, add_sub_assoc, ← smul_sub] at h
    obtain ⟨ht, hy⟩ := p.coeffIn_zero _ h
    rw [sub_eq_zero] at hy
    have hz : z = 0 := extΓ
      (by rw [← fst_s, ← aug_coeff, ← hy, aug_diff_zero, map_zero])
      (by rw [← snd_t, ht, map_zero, map_zero])
    subst z
    rw [map_zero, map_zero] at hy
    simp [ih hy]

private theorem range_shift (z : p.Γ j) (y : p.poly (j + 1))
    (h : p.coeffIn _ (p.s j z) - y ∈ LinearMap.range (p.diff j).lin) :
    p.coeffIn _ (p.t j z) - x • y ∈ LinearMap.range (p.diff j).lin := by
  have h₀ : _ ∈ LinearMap.range (p.diff j).lin := ⟨_, p.diff_coeff j z⟩
  simpa [smul_sub] using (LinearMap.range _).add_mem h₀ ((LinearMap.range _).smul_mem x h)

private theorem coeff_mem_range (z : p.Γ (j + 1)) (h : p.fst (j + 1) z = 0) :
    p.coeffIn _ z ∈ LinearMap.range (p.diff j).lin := by
  obtain ⟨k, hk⟩ := (p.right_chart (j + 1)).ker (p.snd (j + 1) z) (by rw [← glue, h, map_zero])
  induction k generalizing z with
  | zero =>
    have : z = 0 := extΓ (by rw [map_zero, h]) (by simpa using hk)
    simp [this]
  | succ k ih =>
    obtain ⟨w, rfl, hw⟩ := through_t z (m := 0) (by rw [h, smul_zero])
    have := ih (p.s j w) (by rw [fst_s, hw]) (by
      rw [pow_succ, mul_smul, snd_t] at hk
      rwa [snd_s])
    simpa using p.range_shift j w 0 (by simpa)

theorem pencil_exact :
    Function.Exact (p.diff j).lin (p.aug (j + 1)).lin := by
  have aux (y : p.poly (j + 1)) (z : p.Γ (j + 1)) (h : (p.aug _).lin y = p.fst _ z) :
      p.coeffIn _ z - y ∈ LinearMap.range (p.diff j).lin := by
    induction y using p.poly_induction _ generalizing z with
    | zero =>
      rw [sub_zero]
      exact coeff_mem_range p j z (by rw [← h, map_zero])
    | step w y ih =>
      obtain ⟨v, ht, hv⟩ := through_t (z - w) (m := (p.aug _).lin y) (by
        rw [map_sub, ← h, map_add, aug_coeff, map_smul, add_sub_cancel_left])
      rw [← sub_sub, ← map_sub, ← ht]
      exact p.range_shift j v y (ih _ (by rw [fst_s, hv]))
  intro y
  constructor
  · intro hy
    change y ∈ LinearMap.range (p.diff j).lin
    simpa using aux y 0 (by rw [hy, map_zero])
  · rintro ⟨w, rfl⟩
    exact aug_diff_zero ..

variable {p j} in
theorem Good.pencil (h : p.Good j) : SES (p.diff j) (p.aug (j + 1)) :=
  ShortExact.ses ⟨p.injective_diff j,
    LinearMap.range_eq_top.mp (top_le_iff.mp (h.generate _ (fun z => ⟨_, p.aug_coeff _ z⟩))),
    p.pencil_exact j⟩

end Patch

/-! ### Chasing a two-by-three diagram -/

namespace ShortExact

variable {A B D A' B' D' : Type}

theorem prod [Zero D] [Zero D'] {f : A → B} {g : B → D} {f' : A' → B'} {g' : B' → D'}
    (h : ShortExact f g) (h' : ShortExact f' g') :
    ShortExact (Prod.map f f') (Prod.map g g') where
  inj := h.inj.prodMap h'.inj
  surj := h.surj.prodMap h'.surj
  exact := by
    intro y
    change (g y.1, g' y.2) = (0, 0) ↔ _
    rw [Prod.mk.injEq, h.exact, h'.exact, Set.range_prodMap]
    rfl

variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup D'] [Module R D']
  {f : A →ₗ[R] B} {g : B →ₗ[R] D} {f' : A' →ₗ[R] B'} {g' : B' →ₗ[R] D'}
  {i : A →ₗ[R] A'} {j : B →ₗ[R] B'} {k : D →ₗ[R] D'}
  (h : ShortExact f g) (h' : ShortExact f' g')
  (sq : ∀ a, j (f a) = f' (i a)) (sq' : ∀ b, k (g b) = g' (j b))
  (hi : Function.Surjective i)

include h h' sq sq' hi

theorem fill_square (b' : B') (d : D) (w : k d = g' b') :
    ∃ b, j b = b' ∧ g b = d := by
  obtain ⟨b, rfl⟩ := h.surj d
  obtain ⟨a', ha⟩ := (h'.exact (b' - j b)).mp (by rw [map_sub, ← sq', w, sub_self])
  obtain ⟨a, rfl⟩ := hi a'
  exact ⟨f a + b, by rw [map_add, sq, ha, sub_add_cancel],
    by rw [map_add, (h.exact _).mpr ⟨a, rfl⟩, zero_add]⟩

theorem middle_surj (hk : Function.Surjective k) : Function.Surjective j := by
  intro b'
  obtain ⟨d, hd⟩ := hk (g' b')
  obtain ⟨b, hb, _⟩ := h.fill_square h' sq sq' hi b' d hd
  exact ⟨b, hb⟩

theorem exact_kernels
    {fi : LinearMap.ker i →ₗ[R] LinearMap.ker j}
    {gj : LinearMap.ker j →ₗ[R] LinearMap.ker k}
    (hf : ∀ a, (fi a : B) = f a) (hg : ∀ b, (gj b : D) = g b) :
    ShortExact fi gj where
  inj a b he := Subtype.ext (h.inj (by rw [← hf, ← hf, he]))
  surj d := by
    obtain ⟨b, hb, e⟩ := h.fill_square h' sq sq' hi 0 d (by rw [map_zero]; exact d.property)
    exact ⟨⟨b, hb⟩, Subtype.ext ((hg _).trans e)⟩
  exact b := by
    rw [← Subtype.coe_inj, hg, ZeroMemClass.coe_zero, h.exact]
    constructor
    · rintro ⟨a, ha⟩
      have : i a = 0 := h'.inj (by rw [← sq, ha, map_zero]; exact b.property)
      exact ⟨⟨a, this⟩, Subtype.ext ((hf _).trans ha)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, (hf a).symm⟩

end ShortExact

/-! ### Morphisms -/

namespace Patch

open CategoryTheory

variable {u : Sˣ} (p q : Patch R u)

structure Morph where
  l : p.M ⟶ q.M
  r : p.N ⟶ q.N
  g : p.E ⟶ q.E
  sq_l (m : p.M) : q.a (l.lin m) = g.lin (p.a m)
  sq_r (n : p.N) : q.b (r.lin n) = g.lin (p.b n)

namespace Morph

variable {p q} {q' : Patch R u} (A : Morph p q) (B : Morph q q') (j : ℕ)

def pair : p.M × p.N →ₗ[R] q.M × q.N :=
  (A.l.lin.restrictScalars R).prodMap (A.r.lin.restrictScalars R)

def over : p.E →ₗ[R] q.E := A.g.lin.restrictScalars R

theorem square (z : p.M × p.N) :
    q.cech j (A.pair z) = A.over (p.cech j z) := by
  rw [cech_apply, cech_apply, right_apply, right_apply]
  change q.a (A.l.lin z.1) - u ^ j • q.b (A.r.lin z.2) = A.g.lin _
  rw [A.sq_l, A.sq_r, map_sub, A.g.lin.map_smul_of_tower]

theorem good_middle
    (hl : SES A.l B.l) (hr : SES A.r B.r) (hg : SES A.g B.g)
    (hp : p.Good j) (hq' : q'.Good j) : q.Good j :=
  ShortExact.middle_surj
    (show ShortExact A.pair B.pair from hl.shortExact.prod hr.shortExact)
    (show ShortExact A.over B.over from hg.shortExact)
    (A.square _) (B.square _) hp hq'

def act : p.Γ j →ₗ[R] q.Γ j :=
  A.pair.restrict (by
    intro z hz
    change p.cech j z = 0 at hz
    change q.cech j _ = 0
    rw [square, hz, map_zero])

@[simp] theorem fst_act (z : p.Γ j) :
    q.fst j (A.act j z) = A.l.lin (p.fst j z) := rfl

@[simp] theorem snd_act (z : p.Γ j) :
    q.snd j (A.act j z) = A.r.lin (p.snd j z) := rfl

@[simp] theorem act_s (z : p.Γ j) : A.act (j + 1) (p.s j z) = q.s j (A.act _ z) :=
  extΓ (by simp) (by simp)

@[simp] theorem act_t (z : p.Γ j) : A.act (j + 1) (p.t j z) = q.t j (A.act _ z) :=
  extΓ (by simp) (by simp)

variable [IsNoetherianRing R]

def map : p.sections j ⟶ q.sections j :=
  twist (p.identify _) (q.identify _) (A.act j)

@[simp] theorem identify_map (z : p.sections j) :
    q.identify j ((A.map j).lin z) = A.act j (p.identify j z) :=
  equiv_twist ..

theorem map_id (A : Morph p p) (hl : A.l = 𝟙 _) (hr : A.r = 𝟙 _) :
    A.map j = 𝟙 _ := by
  ext z
  apply (p.identify j).injective
  apply extΓ <;> simp [hl, hr]

theorem map_comp (C : Morph p q')
    (hl : C.l = A.l ≫ B.l) (hr : C.r = A.r ≫ B.r) :
    C.map j = A.map j ≫ B.map j := by
  ext z
  apply (q'.identify j).injective
  apply extΓ <;> simp [hl, hr]

theorem map_add (B C : Morph p q)
    (hl : C.l = A.l + B.l) (hr : C.r = A.r + B.r) :
    C.map j = A.map j + B.map j := by
  ext z
  apply (q.identify j).injective
  apply extΓ <;> simp [hl, hr]

theorem ses_map
    (hl : SES A.l B.l) (hr : SES A.r B.r) (hg : SES A.g B.g)
    (hp : p.Good j) : SES (A.map j) (B.map j) :=
  (ses_twist ..).mpr <| ShortExact.exact_kernels
    (show ShortExact A.pair B.pair from hl.shortExact.prod hr.shortExact)
    (show ShortExact A.over B.over from hg.shortExact)
    (A.square j) (B.square j) hp (fun _ => rfl) (fun _ => rfl)

abbrev polyMap : p.poly j ⟶ q.poly j :=
  mapHom _ (A.map j)

@[simp] theorem polyMap_coeff (z : p.Γ j) :
    (A.polyMap j).lin (p.coeffIn j z) = q.coeffIn j (A.act j z) := by
  change (mapHom _ _).lin (unit _ _ ((p.identify j).symm z)) =
    unit _ _ ((q.identify j).symm _)
  rw [mapHom_unit, map, twist_symm]

theorem aug_natural : A.polyMap j ≫ q.aug j = p.aug j ≫ A.l :=
  p.poly_ext j (by simp)

theorem diff_natural :
    A.polyMap j ≫ q.diff j = p.diff j ≫ A.polyMap (j + 1) :=
  p.poly_ext j (by simp)

end Morph

/-- When supported in the second chart, sections recover the second module. -/
theorem snd_bijective (j : ℕ) [Subsingleton p.M] [Subsingleton p.E] :
    Function.Bijective (p.snd j) :=
  ⟨fun _ _ h => extΓ (Subsingleton.elim ..) h,
    fun n => ⟨p.mkΓ j 0 n (Subsingleton.elim ..), rfl⟩⟩

end Patch
end
end
end OAI.NumberTheory.Transcendence.MixedTate.KTheory
