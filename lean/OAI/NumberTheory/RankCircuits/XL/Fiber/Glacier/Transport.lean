module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Case
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Runoff
public import OAI.NumberTheory.RankCircuits.XL.Auto.Batch
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

/-! Pulling `Case` back along an embedding of representations. -/

variable {p q : Primes}
variable {M : Type} [AddCommGroup M] [DistribMulAction GA M] [DistribMulAction GQ M]
variable {N : Type} [AddCommGroup N] [DistribMulAction GA N] [DistribMulAction GQ N]
variable {x y : M}

variable {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
variable (j : F)
variable (aj : ∀ (g : GA) (x : M), j (g • x) = g • j x)
variable (gj : ∀ (s : GQ) (x : M), j (s • x) = s • j x)


section
include aj gj

lemma Shallow.map (hx : Shallow q x) : Shallow q (j x) :=
  ⟨Alt.map hx.alt j aj gj, hx.fixed.map j aj⟩

variable (q)

lemma map_echoTame (t : Kq q) (r : ℕ) (x : M) :
    j (echoTame q t r x) = echoTame q t r (j x) := by
  simp [echoTame, map_sum, aj, gj]

lemma map_downstream (x : M) :
    j (downstream q x) = downstream q (j x) := by
  simp [downstream, map_echoTame q j aj gj, swell, aj]

end

variable [SMulCommClass GA GQ M]

include aj gj in
private lemma runoff_pull (hj : Function.Injective j) {f : N → N}
    (hf : Runoff q f)
    (stay : ∀ x : M, Shallow q x → f (j x) ∈ Set.range j) :
    ∃ d : M → M, Runoff q d ∧ ∀ x, Shallow q x → j (d x) = f (j x) := by
  classical
  let d x := Function.invFun j (f (j x))
  have e (x : M) (hx : Shallow q x) : j (d x) = f (j x) :=
    Function.invFun_eq (stay x hx)
  have map := fun {x : M} (hx : Shallow q x) => hx.map j aj gj
  refine ⟨d, ⟨?_, ?_, ?_, ?_⟩, e⟩
  · intro x y hx hy
    apply hj
    rw [e _ (hx.add hy), map_add, map_add, e _ hx, e _ hy, hf.add (map hx) (map hy)]
  · intro g x hg hx
    apply hj
    rw [e _ (hx.away hg), aj, aj, e _ hx, hf.away hg (map hx)]
  · intro x hx
    apply (stable_map_iff j aj hj).mp
    rw [e _ hx]
    exact hf.sph (map hx)
  · intro x hx hc
    apply (centered_map_iff j aj hj).mp
    rw [e _ hx]
    exact hf.centered (map hx) (hc.map j aj)

include aj gj in
lemma Case.pull (hj : Function.Injective j)
    (stay : ∀ f : N → N, Runoff q f → ∀ x : M, Shallow q x → f (j x) ∈ Set.range j)
    {b : ℕ} (h : Case q N b) :
    Case q M b where
  pos := h.pos
  unram t ht x hx := by
    apply hj
    simpa only [map_nsmul, map_sub, aj, gj, map_zero] using h.unram t ht _ (hx.map j aj)
  es x hx := by
    apply hj
    simpa only [map_nsmul, map_sub, map_add, map_Hec q j aj, aj, gj, map_zero] using
      h.es _ (hx.map j aj)
  high n hn x hx hnew := by
    apply hj
    rw [map_nsmul, map_zero]
    exact h.high n hn _ (Alt.map hx j aj gj) (hnew.map j aj)
  quadratic x hx hnew := by
    dsimp only
    apply hj
    simpa only [map_nsmul, map_sub, gj, map_Up q j aj, map_zero] using
      h.quadratic _ (Alt.map hx j aj gj) (hnew.map j aj)
  mazur := by
    obtain ⟨f, hf, e⟩ := h.mazur
    obtain ⟨d, hd, hdj⟩ := runoff_pull j aj gj hj hf (stay f hf)
    refine ⟨d, hd, fun x hx hnew hz => ?_⟩
    have z : f (j x) = 0 := by rw [← hdj x ⟨hx,hnew.stable⟩, hz, map_zero]
    apply hj
    simpa only [map_nsmul, map_sub, gj, map_Up q j aj, map_zero] using
      e _ (Alt.map hx j aj gj) (hnew.map j aj) z
  wild t ht x hx := by
    apply hj
    simpa only [spill, map_sub, gj, map_zero] using h.wild t ht _ (hx.map j aj)
  dl := by
    obtain ⟨t, ord, e⟩ := h.dl
    refine ⟨t, ord, fun x hx hz => ?_⟩
    apply hj
    rw [map_nsmul, map_echoTame q j aj gj, map_zero]
    apply e _ (hx.map j aj)
    intro k
    rw [← aj, ← map_downstream q j aj gj, hz, map_zero]
