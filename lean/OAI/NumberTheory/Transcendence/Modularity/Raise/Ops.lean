module

public import OAI.NumberTheory.Transcendence.Modularity.Raise.Places
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalAPI

/-!
# Split operators in representations of the quaternionic adèle group
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)

namespace Raising

open JL GLq Filter
open scoped Topology

variable {p q r : Primes} {S : Finset Primes}

abbrev Form (S : Finset Primes) := Rep.{0} ℂ (DAd S)

variable (π : Form S) (h : q ∉ S)

abbrev here := π.pull (sg h)

def sphere : Submodule ℂ π := (here π h).Fixed (K q)
def iw : Submodule ℂ π := (here π h).Fixed (I q)

lemma sphere_le : sphere π h ≤ iw π h :=
  (here π h).Fixed_anti (K0_le ..)

def heck : Module.End ℂ π := T (here π h)
def cent : Module.End ℂ π := GLq.S (here π h)
def gap : Module.End ℂ π :=
  (heck π h).comp (heck π h) - ((q.val + 1 : ℕ)^2) • cent π h

lemma gap_apply (v) : gap π h v =
    heck π h (heck π h v) - (q.val + 1 : ℂ)^2 • cent π h v := by
  unfold gap
  rw [LinearMap.sub_apply, LinearMap.smul_apply,
      ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rfl

def fricke : Module.End ℂ π := π.ρ (sg h (W q))
def bt : Module.End ℂ π := trI (here π h)
def bd (b : Bool) : Module.End ℂ π :=
  if b then -(bt π h).comp (fricke π h) else bt π h

lemma bd_false (v) : bd π h false v = bt π h v := rfl
lemma bd_true (v) : bd π h true v = -(bt π h (fricke π h v)) := rfl

def LocalMap {σ : Form S} (f : π →ₗ[ℂ] σ) : Prop :=
  ∀ x v, f (π.ρ (sg h x) v) = σ.ρ (sg h x) (f v)

variable {π} {σ : Form S}

lemma local_map (f : π.Hom' σ) : LocalMap π h f.toLinearMap :=
  fun _ _ => f.isIntertwining _ _ _ _

lemma local_away (π : Form S) {g} (hg : DAd.split S q g = 1) : LocalMap π h (π.ρ g) :=
  fun x v => DFunLike.congr_fun ((commute_sg h hg x).map π.ρ).eq v

variable {h}

namespace LocalMap
variable {f : π →ₗ[ℂ] σ} (m : LocalMap π h f)
include m

def hom : (here π h).Hom' (here σ h) :=
  ⟨f, fun x => LinearMap.ext (m x)⟩

lemma on_sphere {v} (hv : v ∈ sphere π h) : f v ∈ sphere σ h :=
  fun x => (m x v).symm.trans (congrArg _ (hv x))
lemma on_iw {v} (hv : v ∈ iw π h) : f v ∈ iw σ h :=
  fun x => (m x v).symm.trans (congrArg _ (hv x))

lemma map_heck (v) : f (heck π h v) = heck σ h (f v) := map_T m.hom v
lemma map_cent (v) : f (cent π h v) = cent σ h (f v) := m _ _
lemma map_fricke (v) : f (fricke π h v) = fricke σ h (f v) := m _ _
lemma map_bt (v) : f (bt π h v) = bt σ h (f v) := map_trI m.hom v
lemma map_gap (v) : f (gap π h v) = gap σ h (f v) := by
  rw [gap_apply, map_sub, m.map_heck, m.map_heck, map_smul, m.map_cent, gap_apply]
lemma map_bd (b) (v) : f (bd π h b v) = bd σ h b (f v) := by
  cases b
  · exact m.map_bt v
  · rw [bd_true, map_neg, m.map_bt, m.map_fricke, bd_true]

end LocalMap

lemma mem_sphere {v} : v ∈ sphere π h ↔ ∀ x ∈ K q, π.ρ (sg h x) v = v :=
  (here π h).mem_Fixed

lemma mem_iw {v} : v ∈ iw π h ↔ ∀ x ∈ I q, π.ρ (sg h x) v = v :=
  (here π h).mem_Fixed

section hecke

variable [Hecke] {v : π}

lemma heck_mem (hv : v ∈ sphere π h) : heck π h v ∈ sphere π h :=
  Hecke.T_mem (π := here π h) hv

omit [Hecke] in
lemma cent_mem (hv : v ∈ sphere π h) : cent π h v ∈ sphere π h := by
  refine mem_sphere.mpr fun x hx => ?_
  let c : Commute (π.ρ (sg h x)) (cent π h) := Commute.map (Commute.map (G2.z_comm _ x).symm (sg h)) π.ρ
  exact (DFunLike.congr_fun c.eq v).trans (congrArg _ (mem_sphere.mp hv x hx))

lemma gap_mem (hv : v ∈ sphere π h) : gap π h v ∈ sphere π h := by
  rw [gap_apply]
  exact Submodule.sub_mem _ (heck_mem (heck_mem hv)) (Submodule.smul_mem _ _ (cent_mem hv))

lemma fricke_mem (hv : v ∈ iw π h) : fricke π h v ∈ iw π h :=
  Hecke.W_mem (π := here π h) hv

lemma fricke_twice (hv : v ∈ iw π h) : fricke π h (fricke π h v) = cent π h v :=
  Hecke.W_W (π := here π h) hv

lemma bt_mem (hv : v ∈ iw π h) : bt π h v ∈ sphere π h :=
  Hecke.trI_mem (π := here π h) hv

lemma bd_mem (hv : v ∈ iw π h) (b) : bd π h b v ∈ sphere π h := by
  cases b
  · exact bt_mem hv
  · exact Submodule.neg_mem _ (bt_mem (fricke_mem hv))

lemma bt_fixed (hv : v ∈ sphere π h) : bt π h v = (q.val + 1 : ℂ) • v := by
  rw [← Nat.cast_one, ← Nat.cast_add, Nat.cast_smul_eq_nsmul]
  exact Hecke.trI_fixed (π := here π h) hv

lemma bt_fricke (hv : v ∈ sphere π h) : bt π h (fricke π h v) = heck π h v :=
  Hecke.trI_W (π := here π h) hv

lemma gap_zero (hv : v ∈ sphere π h) (hw : fricke π h v ∈ sphere π h) :
    gap π h v = 0 := by
  rw [gap_apply, ← bt_fricke hv, bt_fixed hw, map_smul, ← bt_fricke hw,
      fricke_twice (sphere_le π h hv), bt_fixed (cent_mem hv),
      smul_smul, ← pow_two, sub_self]

end hecke

variable {J : Subgroup (DAd S)}

namespace Full
variable (hj : Full h J)
include hj

lemma vertex {v : π} : v ∈ π.Fixed J ↔ v ∈ sphere π h ∧ v ∈ π.Fixed (away q J) := by
  rw [π.mem_Fixed, mem_sphere, π.mem_Fixed]
  refine ⟨fun h => ⟨fun _ hx => h _ (hj.single hx), fun _ hg => h _ hg.1⟩, ?_⟩
  rintro ⟨s, a⟩ g hg
  obtain ⟨y, hy, e⟩ := hj.decompose hg
  rw [e, map_mul, Module.End.mul_apply, s _ (hj.proj hg), a y hy]

lemma edgy {v : π} : v ∈ π.Fixed (edge q J) ↔ v ∈ iw π h ∧ v ∈ π.Fixed (away q J) := by
  rw [π.mem_Fixed, mem_iw, π.mem_Fixed]
  refine ⟨fun h => ⟨fun _ hx => h _ (hj.sg_edge hx), fun _ hg => h _ (away_edge _ hg)⟩, ?_⟩
  rintro ⟨s, a⟩ g hg
  obtain ⟨y, hy, e⟩ := hj.decompose hg.1
  rw [e, map_mul, Module.End.mul_apply, s _ hg.2, a y hy]

variable [Hecke] {v : π}

lemma gap_vertex (hv : v ∈ π.Fixed J) : gap π h v ∈ π.Fixed J := by
  refine hj.vertex.mpr ⟨gap_mem (hj.vertex.mp hv).1, π.mem_Fixed.mpr fun g hg => ?_⟩
  rw [(local_away h π hg.2).map_gap, π.mem_Fixed.mp hv g hg.1]

lemma fricke_edge (hv : v ∈ π.Fixed (edge q J)) : fricke π h v ∈ π.Fixed (edge q J) := by
  refine hj.edgy.mpr ⟨fricke_mem (hj.edgy.mp hv).1, π.mem_Fixed.mpr fun g hg => ?_⟩
  rw [(local_away h π hg.2).map_fricke, π.mem_Fixed.mp hv g (away_edge _ hg)]

lemma bd_vertex (hv : v ∈ π.Fixed (edge q J)) (b) : bd π h b v ∈ π.Fixed J := by
  refine hj.vertex.mpr ⟨bd_mem (hj.edgy.mp hv).1 _, π.mem_Fixed.mpr fun g hg => ?_⟩
  rw [(local_away h π hg.2).map_bd, π.mem_Fixed.mp hv g (away_edge _ hg)]

end Full

lemma Full.gap_comm [Hecke] (hj : Full h J) {g} (hg : g ∈ J) {v} (hv : v ∈ sphere π h) :
    π.ρ g (gap π h v) = gap π h (π.ρ g v) := by
  obtain ⟨y, hy, e⟩ := hj.decompose hg
  rw [e, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      mem_sphere.mp hv _ (hj.proj hg), mem_sphere.mp (gap_mem hv) _ (hj.proj hg)]
  exact (local_away h π hy.2).map_gap _

def Cycle (π : Form S) (h : q ∉ S) (v : π) : Prop :=
  v ∈ iw π h ∧ ∀ b, bd π h b v = 0

lemma Cycle.map {v} (hv : Cycle π h v) {f : π →ₗ[ℂ] σ} (m : LocalMap π h f) :
    Cycle σ h (f v) :=
  ⟨m.on_iw hv.1, fun b => by rw [← m.map_bd, hv.2, map_zero]⟩

end Raising
end OAI.NumberTheory.Transcendence.Modularity
