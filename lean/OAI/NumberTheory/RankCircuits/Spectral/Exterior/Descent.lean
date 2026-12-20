module

public import OAI.NumberTheory.RankCircuits.Spectral.Exterior.Deck

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Exterior

open EC Matrix Filter

section Limit

variable {I X : Type*}

private theorem limfd (L : (I → ℂ) →ₗ[ℂ] ℂ) (V : Submodule ℂ (X → ℂ))
    [FiniteDimensional ℂ V] (f : I → X → ℂ) (h : ∀ i, f i ∈ V) :
    (fun x => L (fun i => f i x)) ∈ V := by
  let b := Module.finBasis ℂ V
  let c j i := b.repr ⟨f i, h i⟩ j
  have e (i) : (∑ j, c j i • b j) = ⟨f i, h i⟩ := b.sum_repr _
  have e' x : (fun i => f i x) = ∑ j, ((b j).val x) • c j := by
    funext i
    have := congrArg (fun v : V => v.val x) (e i)
    simpa [Submodule.coe_sum, Finset.sum_apply, mul_comm] using this.symm
  convert (∑ j, L (c j) • b j).property using 1
  funext x
  rw [e' x]
  simp [ Finset.sum_apply, mul_comm]

private theorem linlimit (l : Filter I) [l.NeBot] :
    ∃ L : (I → ℂ) →ₗ[ℂ] ℂ, (∀ a, L (fun _ => a) = a) ∧
      ∀ f g, f =ᶠ[l] g → L f = L g := by
  let q : (I → ℂ) →ₗ[ℂ] Germ l ℂ := ⟨⟨fun f => f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let i : ℂ →ₗ[ℂ] Germ l ℂ :=
    q.comp (⟨⟨fun a _ => a, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : ℂ →ₗ[ℂ] (I → ℂ))
  have inj : Function.Injective i := by
    intro a b h
    change (((fun _ => a) : I → ℂ) : Germ l ℂ) = ↑((fun _ => b) : I → ℂ) at h
    exact (Germ.coe_eq.mp h).exists.choose_spec
  obtain ⟨L, e⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨L.comp q, fun a => DFunLike.congr_fun e a,
    fun _ _ h => congrArg L (Germ.coe_eq.mpr h)⟩

end Limit

variable {ι : Type*} [Fintype ι]
    {T : Theta} {n : ℕ} {D E : Matrix ι ι ℤ} {z w : ι → Z}
    {f g : (ι → Z) → ℂ}

private def avg (n : ℕ) (D : Matrix ι ι ℤ) (a : ι → ℤ) (l : Z)
    (f : (ι → Z) → ℂ) :=
  (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, deck D a (k • l) f

private theorem avgfix (hf : Loose T n D z f) (a) {l} (hl : pr l = 0) :
    deck D a l (avg n D a l f) = avg n D a l f := by
  unfold avg
  rw [map_smul, map_sum]
  have e (k : ℕ) : deck D a l (deck D a (k • l) f) =
      deck D a ((k+1) • l) f := by
    rw [succ_nsmul', deck_add hl (by simp [hl])]
  simp_rw [e]; congr 1
  have h := Finset.sum_range_succ' (fun k => deck D a (k • l) f) n
  rw [Finset.sum_range_succ, hf.fixed a hl, zero_smul, deck_zero] at h
  exact add_right_cancel h.symm

private abbrev Moves (ι : Type*) := (ι → ℤ) × {l : Z // pr l = 0}

private def Good (T : Theta) (n : ℕ) (D : Matrix ι ι ℤ) (z : ι → Z)
    (s : Finset (Moves ι)) (f : (ι → Z) → ℂ) : Prop :=
  Loose T n D z f ∧ ∀ m ∈ s, deck D m.1 m.2.val f = f

private theorem upgrade [DecidableEq (Moves ι)]
    (sym : D.IsSymm) {s} (hf : Good T n D z s f) (m : Moves ι) :
    Good T n D z (insert m s) (avg n D m.1 m.2.val f) := by
  have per (k : ℕ) : pr (k • m.2.val) = 0 := by rw [map_nsmul, m.2.property, smul_zero]
  constructor
  · exact Loose.smul (Loose.sum (fun k _ => hf.1.shift sym m.1 (per k))) _
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact avgfix hf.1 _ b.2.property
    · rw [avg, map_smul, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ =>
        by rw [deck_comm sym b.2.property (per k), hf.2 b hb]

private theorem lim_good (hn : n ≠ 0)
    (L : (Finset (Moves ι) → ℂ) →ₗ[ℂ] ℂ)
    (hL : ∀ u v, u =ᶠ[atTop] v → L u = L v)
    {f : Finset (Moves ι) → (ι → Z) → ℂ} (hf : ∀ s, Good T n D z s (f s)) :
    Sec T D z (fun x => L (fun s => f s x)) := by
  classical
  refine Loose.strict ?_ hn ?_
  · intro a x
    refine Theta.Sec.congr (Theta.mem_space.mp (limfd L _
      (fun s t => cut D (f s) a x ((n:ℤ) • t)) (fun s => (hf s).1 a x))) ?_
    intro t
    simp only [cut]
    rw [mul_comm (L _), ← smul_eq_mul, ← map_smul]
    congr 1
    funext s
    exact mul_comm _ _
  · intro a l hl
    funext x
    let m : Moves ι := ⟨a, l, hl⟩
    have comm :
        deck D a l (fun x => L (fun s => f s x)) x =
        L (fun s => deck D a l (f s) x) := by
      simp only [deck_apply, cut]
      rw [mul_div_assoc, mul_comm (L _), ← smul_eq_mul, ← map_smul]
      congr 1
      funext s
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [comm]
    refine hL _ _ ?_
    filter_upwards [eventually_ge_atTop ({m} : Finset (Moves ι))] with s hs
    exact congrFun ((hf s).2 m (hs (by simp))) x

theorem descent (hn : n ≠ 0) (sym : D.IsSymm)
    {s t h : (ι → Z) → ℂ}
    (hs : Sec T E w s) (ht : Sec T E w t) (hh : Sec T (E+D) (w+z) h)
    (hf : Loose T n D z f) (hg : Loose T n D z g) (eqn : h = s*f + t*g) :
    ∃ u v, Sec T D z u ∧ Sec T D z v ∧ h = s*u + t*v := by
  classical
  have finite (S : Finset (Moves ι)) :
      ∃ u v, Good T n D z S u ∧ Good T n D z S v ∧ h = s*u + t*v := by
    induction S using Finset.induction_on with
    | empty => exact ⟨f, g, ⟨hf, by simp⟩, ⟨hg, by simp⟩, eqn⟩
    | insert m S _ ih =>
      obtain ⟨u, v, hu, hv, e⟩ := ih
      refine ⟨_, _, upgrade sym hu m, upgrade sym hv m, ?_⟩
      have ek (k : ℕ) :
          s * deck D m.1 (k • m.2.val) u + t * deck D m.1 (k • m.2.val) v = h := by
        have per : pr (k • m.2.val) = 0 := by rw [map_nsmul, m.2.property, smul_zero]
        have eq := hh.fixed m.1 per
        conv_lhs at eq => rw [e, map_add, deck_mul, deck_mul, hs.fixed m.1 per, ht.fixed m.1 per]
        exact eq
      rw [avg, avg, mul_smul_comm, mul_smul_comm, ← smul_add, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      simp_rw [ek, Finset.sum_const, Finset.card_range]
      rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn)]
  choose u v hu hv e using finite
  obtain ⟨L, hconst, hL⟩ := linlimit (atTop : Filter (Finset (Moves ι)))
  refine ⟨_, _, lim_good hn L hL hu, lim_good hn L hL hv, ?_⟩
  funext x
  rw [← hconst (h x)]
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [← smul_eq_mul (s x), ← smul_eq_mul (t x), ← map_smul, ← map_smul, ← map_add]
  exact congrArg L (funext fun S => congrFun (e S) x)

end OAI.NumberTheory.RankCircuits.Spectral.Exterior
