module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Bend
public import OAI.NumberTheory.RankCircuits.LT.Geo.Jacobian
public import OAI.NumberTheory.RankCircuits.LT.Geo.Ribbon
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

open XL.Auto
open scoped Matrix.Norms.Operator

variable {K : Type} [NontriviallyNormedField K] [ProperSpace K]

private theorem Drift.eye {M G L : Type}
    [NormedRing M] [NormedAlgebra K M] [FiniteDimensional K M]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup L] [TopologicalSpace L]
    (d : Drift K M) {u : G →* M} (hu : IsOpenEmbedding u)
    {i : L →* G} (hi : IsEmbedding i)
    (fixed : ∀ g, d.a (u g) = u g ↔ ∃ t, i t = g)
    (g₀ : G) :
    ∃ e : Eye i, g₀ ∈ e.dom ∧ e.q g₀ = 1 ∧
      ∀ g ∈ e.dom, u (i (e.q g)) = d.proj (u (g*g₀⁻¹)) := by
  let p (g) := d.proj (u (g*g₀⁻¹))
  have pc : Continuous p := d.proj.continuous_of_finiteDimensional.comp
    (hu.continuous.comp (continuous_id.mul continuous_const))
  let S := p ⁻¹' range u
  have ex (g) (hg : g ∈ S) : ∃ t, u (i t) = p g := by
    obtain ⟨x,hx⟩ := hg
    obtain ⟨t,rfl⟩ := (fixed x).mp (by rw [hx]; exact d.fixed _)
    exact ⟨t,hx⟩
  choose! q eq using ex
  have pm (t g) (hg : g ∈ S) : u (i (t*q g)) = p (i t * g) := by
    rw [map_mul,map_mul,eq _ hg]
    unfold p
    rw [mul_assoc,map_mul u (i t),d.proj_mul ((fixed _).mpr ⟨t,rfl⟩)]
  have stable (t g) (hg : g ∈ S) : i t * g ∈ S := ⟨_,pm t g hg⟩
  have one : u (i 1) = p g₀ := by simp [p,d.proj_one,-map_mul]
  have base : g₀ ∈ S := ⟨_,one⟩
  have emb := hu.isEmbedding.comp hi
  let e : Eye i := {
    dom := S
    q := q
    op := hu.isOpen_range.preimage pc
    cont := emb.continuousOn_iff.mpr (pc.continuousOn.congr fun _ hg => eq _ hg)
    stable := stable
    q_mul := fun t g hg => emb.injective ((eq _ (stable t g hg)).trans (pm t g hg).symm)
  }
  exact ⟨e,base,emb.injective ((eq _ base).trans one.symm),eq⟩

variable {R S : Type} [NormedCommRing R] [NormedCommRing S]
    [ProperSpace R] [ProperSpace S]

theorem matOpen : IsOpenEmbedding (GL2.mat (R := R)) := by
  have : CompleteSpace (Pane R) := inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → R))
  exact (Units.isOpenEmbedding_val (R := Pane R)).comp GL2.homeomorph.isOpenEmbedding

omit [ProperSpace R] in
theorem glmap_emb {i : S →+* R} (h : IsEmbedding i) : IsEmbedding (GL2.map i) := by
  have m : IsEmbedding (i.mapMatrix : Pane S → Pane R) :=
    IsEmbedding.piMap fun _ => IsEmbedding.piMap fun _ => h
  apply IsEmbedding.of_comp (GL2.continuous_map h.continuous) GL2.continuous_mat
  have e : GL2.mat ∘ GL2.map i = i.mapMatrix ∘ GL2.mat := funext fun g => GL2.mat_map ..
  rw [e]
  exact m.comp matOpen.isEmbedding

variable [NormedAlgebra K R] [FiniteDimensional K R] [CharZero K] [JacGround K] [VectorJac K]
    {i : S →+* R} {σ : R →+* R} {n : ℕ} {p : Reed S} {δ : GL2 R} {k : ℕ}

theorem Sail.ribbon (s : Sail i σ n) (hi : IsEmbedding i) (cσ : Continuous σ)
    (hδ : bfold (GL2.map σ) n δ = GL2.map i p.mat)
    (hK : ∀ c, σ (algebraMap K R c) = algebraMap K R c)
    (hk : 0 < k) (μ : Measure (GL2 R)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    Ribbon μ (fun x => traceDet (bfold (GL2.map σ) n x)) (whirl σ δ) (p.inc i)
      (fun t => traceDet (GL2.map i ((t : GL2 S) ^ (k*n) * p.mat)))
      ‖(s.drift hδ K hK).vol k‖ := by
  have emb : IsEmbedding (p.inc i) :=
    (glmap_emb hi).comp IsInducing.subtypeVal.isEmbedding
  refine ⟨continuous_traceDet.comp (continuous_bfold (GL2.continuous_map cσ) n),
    continuous_whirl _ cσ _, emb.continuous,
    continuous_traceDet.comp ((glmap_emb hi).continuous.comp
      ((continuous_subtype_val.pow _).mul continuous_const)),
    (fun y => by simpa using s.fiber hδ y), s.stabilizer hδ, ?_⟩
  intro g₀
  let d := s.drift hδ K hK
  obtain ⟨e,dom,one,eq⟩ := d.eye matOpen emb
    (fun g => (bend_fixed ..).trans (s.fixed_whirl hδ g)) g₀
  let F (x) := whirl σ (p.inc i (e.q x) ^ k * δ) x
  refine ⟨e,F,dom,one, ?_, ?_⟩
  · intro x _
    dsimp only [F,whirl]
    rw [bfold_traceDet_action σ s.period, s.radial hδ]
  · intro x hx hq
    refine ⟨by simp [F,hq], ?_⟩
    let α : GL2 R →* GL2 R := (MulAut.conj δ).toMonoidHom.comp (GL2.map σ)
    refine pulse_orbit GL2.mat matOpen μ d.proj d.a.toLinearMap
      d.proj_one (fun _ => d.proj_mul (d.fixed _)) d.fixed α
      (fun g => (bend_mat ..).symm) δ g₀ x k (d.vol_ne_zero hk) F
      (by rw [← eq x hx,hq,map_one,map_one]) ?_
    filter_upwards [e.op.eventually_mem hx] with g hg
    rw [← eq g hg, ← map_pow, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    change g⁻¹ * (_ * δ) * GL2.map σ g =
      g⁻¹ * _ * (δ * GL2.map σ g * δ⁻¹) * δ
    simp [mul_assoc]

end OAI.NumberTheory.RankCircuits.LT.Geo
