module

public import OAI.NumberTheory.Langlands.WireSys.Sample
public import OAI.NumberTheory.Langlands.WireSys.AttainedBasic
import OAI.NumberTheory.Langlands.WireSys.AttainedTest
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Attainment-closed subsystems and the replica test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

open Filter Topology

variable {C : Ac} [Tensor C] {S T : WireSys C} {X : C}

namespace Sample

/-- Map a sample along an embedding. -/
def map (f : S.Emb T) (a : S.Sample X) : T.Sample X :=
  ⟨a.Y, by rw [← f.mass_eq]; exact a.pos, f a.p⟩

variable (f : S.Emb T) (a b : S.Sample X)

@[simp] theorem map_avg : (map f a).avg = a.avg := by
  dsimp only [avg, map]
  rw [f.mass_eq, f.rk_app]

@[simp] theorem map_err (x : S.pred X) : (map f a).err (f x) = a.err x := by
  dsimp only [err, map]
  rw [f.mass_eq, ← f.app_cyl, f.dist_app]

@[simp] theorem D_map : (map f a).D (map f b) = a.D b := by
  dsimp only [D, replicaDist, map, TensorPP.cyl12, TensorPP.cyl13]
  simp only [f.mass_eq, ← f.app_cyl, ← f.app_map, f.dist_app]

@[simp] theorem converges_map (a : ℕ → S.Sample X) (x : S.pred X) :
    Converges (fun n => map f (a n)) (f x) ↔ Converges a x := by
  simp only [converges_iff, map_err]

@[simp] theorem isCauchy_map (a : ℕ → S.Sample X) :
    IsCauchy (fun n => map f (a n)) ↔ IsCauchy a := by
  simp only [isCauchy_iff, D_map]

end Sample

namespace Emb

open Sample

variable (f : S.Emb T)

/-- A cut approximable from the range is one obtained by attaining
a sequence from the source. -/
theorem approx_range_iff (x : T.pred X) :
    f.range.Approx x ↔ ∃ a : ℕ → S.Sample X, Converges (fun n => (a n).map f) x := by
  constructor
  · intro h
    obtain ⟨ε, -, he, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    have (n : ℕ) : ∃ a : S.Sample X, (a.map f).err x < ε n := by
      obtain ⟨Y, _, hY, ⟨p, rfl⟩, d⟩ := h _ (he n)
      exact ⟨⟨Y, by rwa [f.mass_eq], p⟩, (div_lt_iff₀ hY).mpr d⟩
    choose a ha using this
    exact ⟨a, ⟨squeeze_zero (fun _ => err_nonneg ..) (fun n => (ha n).le) lim⟩⟩
  · rintro ⟨a, ha⟩ ε he
    obtain ⟨n, hn⟩ := (ha.tendsto.eventually (gt_mem_nhds he)).exists
    have hp := ((a n).map f).pos
    exact ⟨(a n).Y, f (a n).p, hp, app_mem_range .., (div_lt_iff₀ hp).mp hn⟩

theorem attainClosed_range [S.Attained] : f.range.AttainClosed := by
  intro X x hx
  obtain ⟨a, ha⟩ := (f.approx_range_iff x).mp hx
  obtain ⟨y, hy⟩ := S.sequential ((isCauchy_map ..).mp ha.isCauchy)
  exact ⟨y, ((converges_map ..).mpr hy).unique ha⟩

theorem attained [T.Attained] (hf : f.range.AttainClosed) : S.Attained := by
  apply Sequential.attained
  intro X a ha
  obtain ⟨x, hx⟩ := T.sequential ((isCauchy_map f a).mpr ha)
  obtain ⟨y, rfl⟩ := hf ((f.approx_range_iff x).mpr ⟨a, hx⟩)
  exact ⟨y, (converges_map ..).mp hx⟩

theorem image_attain [S.Attained] (U : S.Sub) :
    f.image U.attain = (f.image U).attain :=
  f.image_attain_of_attainClosed U f.attainClosed_range

end Emb

namespace Sub

theorem AttainClosed.attained [S.Attained] {U : S.Sub} (h : U.AttainClosed) :
    U.sys.Attained :=
  U.incl.attained (by rwa [Emb.range_incl])

theorem attainClosed_of_attained (U : S.Sub) [U.sys.Attained] : U.AttainClosed := by
  rw [← Emb.range_incl U]
  exact U.incl.attainClosed_range

instance [S.Attained] (U : S.Sub) : U.attain.sys.Attained :=
  U.attainClosed_attain.attained

end Sub
end OAI.NumberTheory.Langlands.WireSys
