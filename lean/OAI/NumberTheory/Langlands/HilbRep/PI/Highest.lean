module

public import OAI.NumberTheory.Langlands.HilbRep.Proj
public import OAI.NumberTheory.Langlands.HilbRep.Subrep
public import OAI.NumberTheory.Langlands.HilbRep.PI.Alternation
import OAI.NumberTheory.Langlands.ProjBasic
import OAI.NumberTheory.Langlands.HilbRep.PI.Capelli

/-!
# The corner identity on highest-weight-like finite-dimensional modules

It suffices to have semisimplicity (via adjoints) and an Iwasawa reduction
for a single matrix coefficient on each simple constituent.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.HilbRep.PI

open Module
open scoped InnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] {π : HilbRep G}

def Detect (π : HilbRep G) (K : Subgroup G) : Prop :=
  ∃ f : π →L[ℂ] ℂ, f ≠ 0 ∧ ∀ g, ∃ (k : K) (z : ℂ),
    ∀ x, f (π.ρ g x) = z * f (π.ρ k x)

structure Highest (π : HilbRep G) (K : Subgroup G) : Prop where
  fd : FiniteDimensional ℂ π
  adj (g) : ∃ h, ∀ x y, ⟪x,π.ρ g y⟫_ℂ = ⟪π.ρ h x,y⟫_ℂ
  detect (A : Subrep π) : A.rep.Irred → Detect A.rep K

variable {K : Subgroup G}

private theorem separation (h : Highest π K) {x : π} (hx : x ≠ 0) :
    ∃ A : Subrep π, A.rep.Irred ∧ π.Intertwines A.rep A.proj ∧ A.proj x ≠ 0 := by
  classical
  let C := Subrep.cyclic x
  have : FiniteDimensional ℂ π := h.fd
  have hC : C.S ≠ ⊥ := fun he => hx (he.le (Subrep.mem_cyclic x))
  have H : ∃ n, ∃ A ≤ C, A.S ≠ ⊥ ∧ finrank ℂ A.S = n :=
    ⟨_,C,le_rfl,hC,rfl⟩
  obtain ⟨A,hA,hn,hd⟩ := Nat.find_spec H
  refine ⟨A,A.irred_of_minimal hn ?_,?_,?_⟩
  · intro B hb hne
    exact (Submodule.eq_of_le_of_finrank_le hb
      (hd.le.trans (Nat.find_min' H ⟨B,hb.trans hA,hne,rfl⟩))).ge
  · intro g y
    obtain ⟨k,hk⟩ := h.adj g
    apply ext_inner_left ℂ
    intro v
    rw [A.inner_proj_right, hk, ← A.intertwines_emb, ← A.inner_proj_right]
    rw [← A.emb.inner_map_map (A.rep.ρ k v), ← A.emb.inner_map_map v,
      A.intertwines_emb, A.intertwines_emb, hk]
  · intro he
    let W : Subrep π := {
      S := A.Sᗮ
      closed := A.S.isClosed_orthogonal
      stable := by
        intro g y hy v hv
        obtain ⟨k,hk⟩ := h.adj g
        rw [hk]; exact hy _ (A.stable _ hv) }
    have hh : A.S ≤ A.Sᗮ := hA.trans (W.cyclic_le
      (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp he))
    exact hn (le_bot_iff.mp fun v hv => inner_self_eq_zero.mp (hh hv v hv))

def word (π : HilbRep G) (τ : UDual K) {d : ℕ} (g h : Fin d → G) : π →L[ℂ] π :=
  let e : π →L[ℂ] π := (π.res K).proj τ
  capelli (fun i => e * π.ρ (g i) * e) (π.ρ ∘ h)

variable [IsTopologicalGroup G] [CompactSpace K]

private theorem Detect.rank (hi : π.Irred) (hd : Detect π K) (τ : UDual K) :
    FiniteDimensional ℂ ((π.res K).proj τ).range ∧
    finrank ℂ ((π.res K).proj τ).range ≤ τ.dim^2 := by
  obtain ⟨f,hf,he⟩ := hd
  let V := ((π.res K).proj τ).range
  let L : V →ₗ[ℂ] (Fin τ.dim × Fin τ.dim → ℂ) := LinearMap.pi (fun ij =>
    (f ∘L (π.res K).matrixUnit τ ij.1 ij.2).toLinearMap.comp V.subtype)
  have h : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr ?_
    intro x hx
    apply Subtype.ext
    by_contra hn
    apply hf
    refine ContinuousLinearMap.ext_on (hi.dense_cyclic hn) ?_
    rintro _ ⟨g,rfl⟩
    obtain ⟨k,z,hk⟩ := he g
    have hz i j : f ((π.res K).matrixUnit τ i j x) = 0 :=
      congrFun hx (i,j)
    have h : f ((π.res K).ρ k x) = 0 := by
      rw [← ((π.res K).mem_range_proj τ).mp x.property,(π.res K).ρ_proj]
      simp [hz]
    rw [hk]
    exact (congrArg (z * ·) h).trans (mul_zero z)
  refine ⟨Module.Finite.of_injective L h, ?_⟩
  simpa [sq] using LinearMap.finrank_le_finrank_of_injective h

def degree (τ : UDual K) : ℕ := (τ.dim^2)^2+1

theorem Highest.word_zero (hp : Highest π K)
    (τ : UDual K) (g h : Fin (degree τ) → G) :
    word π τ g h = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  by_contra hx
  obtain ⟨A,hi,hp',hne⟩ := separation hp hx
  obtain ⟨_,hd⟩ := (hp.detect A hi).rank hi τ
  let E : π →L[ℂ] π := (π.res K).proj τ
  let e : End ℂ A.rep := ((A.rep.res K).proj τ).toLinearMap
  let r (a : π →L[ℂ] π) (b : End ℂ A.rep) :=
    ∀ y, A.proj (a y) = b (A.proj y)
  have c : Closed r := {
    one := fun _ => rfl
    add := by unfold r; intros; simp [*]
    smul := by unfold r; intros; simp [*]
    mul := by unfold r; intros; simp [*] }
  let t (k : G) : End ℂ A.rep := (A.rep.ρ k).toLinearMap
  have he : r E e := Intertwines.proj (π := π.res K) (σ := A.rep.res K)
    (T := A.proj) τ (fun k => hp' k)
  have ht k : r (π.ρ k) (t k) := hp' k
  have hm : r (word π τ g h) (capelli (fun i => e * t (g i) * e) (t ∘ h)) :=
    c.capelli (fun i => c.mul (c.mul he (ht (g i))) he) (fun i => ht (h i))
  apply hne
  rw [hm, finite (d := degree τ) e _ (Nat.lt_succ_of_le (Nat.pow_le_pow_left hd _))
    (fun i => t (g i)), LinearMap.zero_apply]
  exact fun _ => ⟨_,rfl⟩

end OAI.NumberTheory.Langlands.HilbRep.PI
