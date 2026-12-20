module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Flute.Spot

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT


open Filter Topology

namespace Flute

variable {K R : Type} [Field K] [Infinite K] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [FirstCountableTopology R]

/-- If a cocompact infinite subfield is killed by a nondegenerate
additive character, then it's its own orthogonal. -/
theorem self_dual
    (d : K →+* R)
    (cocompact : ∃ S : Set R, IsCompact S ∧ ∀ x, ∃ a, x + d a ∈ S)
    (ψ : AddChar R ℂ) (cont : Continuous ψ)
    (triv : ∀ a, ψ (d a) = 1)
    (sep : ∀ x, (∀ z, ψ (x*z) = 1) → x = 0)
    (x : R) (hx : ∀ a, ψ (x * d a) = 1) :
    ∃ a, x = d a := by
  obtain ⟨S,cS,cov⟩ := cocompact
  -- tube around zero
  obtain ⟨U,V,oU,_,mem,sub,small⟩ :=
    generalized_tube_lemma (s:={(0:R)}) isCompact_singleton cS
      (n:={p | ‖ψ (p.1 * p.2) - 1‖ < 1}) (isOpen_lt (by fun_prop) continuous_const)
      (by rintro ⟨_,b⟩ ⟨rfl,_⟩; simp)
  have tiny {a b : K} (h : x * d a + d b ∈ U) : x * d a + d b = 0 := by
    let y := x * d a + d b
    have inv c : ψ (y * d c) = 1 := by
      unfold y
      rw [add_mul, mul_assoc, ← map_mul, ← map_mul, ψ.map_add_eq_mul, hx, triv, mul_one]
    let f z := ‖ψ (y*z) - 1‖
    obtain ⟨z,hz,hmax⟩ := cS.exists_isMaxOn
      (by obtain ⟨_,h⟩ := cov 0; exact ⟨_,h⟩) (f:=f) (by unfold f; fun_prop)
    have le t : f t ≤ f z := by
      obtain ⟨c,hc⟩ := cov t
      simpa [f,mul_add,ψ.map_add_eq_mul,inv] using hmax hc

    have lt : ‖ψ (y*z) - 1‖ < 1 := small (a:=(y,z)) ⟨h,sub hz⟩
    have big : 1 < ‖ψ (y*z) + 1‖ := by
      have := norm_sub_le (ψ (y*z) + 1) (ψ (y*z) - 1)
      rw [show _ - _ = (2:ℂ) by ring] at this
      norm_num at this
      linarith
    have vanish : f z ≤ 0 := by
      by_contra! pos
      have := le (z+z)
      unfold f at *
      rw [mul_add, ψ.map_add_eq_mul, show ψ (y*z)*ψ (y*z)-1=(ψ (y*z)-1)*(ψ (y*z)+1) by ring, norm_mul] at this
      nlinarith
    exact sep y fun t => sub_eq_zero.mp (norm_le_zero_iff.mp ((le t).trans vanish))
  -- pigeonhole translated multiples
  let e := Infinite.natEmbedding K
  choose b hb using fun n => cov (x * d (e n))
  let g n := x * d (e n) + d (b n)
  obtain ⟨z,_,i,hi,lim⟩ := cS.tendsto_subseq (x:=g) hb
  have sub : Tendsto (fun n => g (i n) - g (i (n+1))) atTop (𝓝 0) := by
    simpa using lim.sub (lim.comp (tendsto_add_atTop_nat 1))
  obtain ⟨n,hn⟩ := (sub.eventually (oU.mem_nhds (mem (Set.mem_singleton _)))).exists
  dsimp [g] at hn
  rw [add_sub_add_comm, ← mul_sub, ← map_sub d, ← map_sub d] at hn
  let a := e (i n) - e (i (n+1))
  have ha : a ≠ 0 := sub_ne_zero.mpr (e.injective.ne (hi (Nat.lt_succ_self _)).ne)
  have eq : x * d a = -d _ := eq_neg_of_add_eq_zero_left (tiny hn)
  refine ⟨(-(b (i n) - b (i (n+1)))) * a⁻¹, ?_⟩
  rw [map_mul,map_neg, ← eq, mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]
