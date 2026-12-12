module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeForms
public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiSymbols
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CDom

/-!
# Weight two Eichler–Shimura (spec)

At each sufficiently fine full level, parabolic classes over ℂ are
two copies of adelic cusp forms at that level, naturally w.r.t.
level/conjugation. Additionally, this comparison comes from a map
to symbols.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC
open Pat

structure ES where
  es (m : Lvl) : Par (K m) ℂ ≃ₗ[ℂ] (Fin 2 → (A.rep 2).Fixed (K m))
  symbol : (Fin 2 → A.rep 2) →ₗ[ℂ] (Ind → ℂ)
  symbol_injective : Function.Injective symbol
  symbol_is (f) : IsSymbol (symbol f)
  symbol_ρ (g : GLAd) (f : Fin 2 → A.rep 2) :
    symbol (fun i => (A.rep 2).ρ g (f i)) = shift g (symbol f)
  symbol_es (m) (x : Par (K m) ℂ) {g a} (ha : a ∈ loop (K m) g) :
    symbol (fun i => (es m x i).val) (a,g) = x.val (a,g)

/-- Existence node. -/
def ParES := Nonempty ES

namespace ES

variable (P : ES) {m n : Lvl} {g : GLAd}

lemma es_eq_of_symbol {f : Fin 2 → (A.rep 2).Fixed (K m)} {x : Par (K m) ℂ}
    (h : ∀ g, ∀ a ∈ loop (K m) g, P.symbol (fun i => (f i).val) (a,g) = x.val (a,g)) :
    P.es m x = f := by
  obtain ⟨y,rfl⟩ := (P.es m).surjective f
  congr 1
  exact Par.ext (fun g a ha => (h g a ha).symm.trans (P.symbol_es m y ha))

lemma symbol_mem {L : Subgroup GLAd} (f : Fin 2 → A.rep 2)
    (hf : ∀ i, f i ∈ (A.rep 2).Fixed L) : P.symbol f ∈ Scalar L ℂ := by
  refine ⟨P.symbol_is f, fun a g k => ?_⟩
  change shift k (P.symbol f) (a,g) = P.symbol f (a,g)
  rw [← symbol_ρ, show (fun i => (A.rep 2).ρ k (f i)) = f from
    funext fun i => (A.rep 2).mem_Fixed.mp (hf i) _ k.2]

lemma es_pull (h : Dom m n g) (x : Par (K m) ℂ) (i) :
    (P.es n (Par.pull g h.2 x) i).val = (A.rep 2).ρ g (P.es m x i) := by
  have hf (j) : (A.rep 2).ρ g (P.es m x j) ∈ (A.rep 2).Fixed (K n) := by
    rw [Rep.mem_Fixed]
    intro k hk
    rw [← Module.End.mul_apply, ← map_mul, show k*g = g*(g⁻¹*k*g) by group,
      map_mul, Module.End.mul_apply, (A.rep 2).mem_Fixed.mp (P.es m x j).property _ (h.conj hk)]
  rw [P.es_eq_of_symbol (f := fun i => ⟨_, hf i⟩)]
  · intro g' a ha
    rw [Par.pull_apply _ _ _ ha, symbol_ρ]
    exact P.symbol_es m x (loop_shift _ h.2 ha)

variable {L : Subgroup GLAd}

/-- To classical-level symbols. -/
def toSymbol (L : Subgroup GLAd) :
    (Fin 2 → (A.rep 2).Fixed L) →ₗ[ℂ] Scalar L ℂ where
  toFun f := ⟨_, P.symbol_mem (fun i => (f i).val) (fun i => (f i).property)⟩
  map_add' f f' := Subtype.ext <| map_add P.symbol (fun i => (f i).val) (fun i => (f' i).val)
  map_smul' c f := Subtype.ext <| map_smul P.symbol c (fun i => (f i).val)

lemma toSymbol_val (f : Fin 2 → (A.rep 2).Fixed L) :
    (P.toSymbol L f).val = P.symbol (fun i => (f i).val) := rfl

lemma restrict_toSymbol (f : Fin 2 → (A.rep 2).Fixed (K m)) :
    Scalar.restrict (P.toSymbol _ f) = (P.es m).symm f :=
  (LinearEquiv.eq_symm_apply ..).mpr <| P.es_eq_of_symbol fun _ _ ha =>
    (Scalar.restrict_apply (P.toSymbol _ f) ha).symm

open Filter Function

lemma par_ext (c : L.IsCO) (m : Lvl) {x y : Par L ℂ}
    (h : ∀ g, ∀ a ∈ loop L g, a ∈ loop (K m) g →
      x.val (a,g) = y.val (a,g)) : x = y := by
  refine Par.ext fun g a ha => ?_
  have := c.compactSpace
  let I := (K m).subgroupOf L
  have : Finite (L ⧸ I) := I.quotient_finite_of_isOpen
    (((K_co m).subgroupOf c.isClosed).isOpen)
  have : I.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n,hn,_,he⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := I)
    Subgroup.FiniteIndex.index_ne_zero (turn L g ⟨a,ha⟩)
  rw [← map_pow] at he
  have hp (z : Par L ℂ) (k : ℕ) : z.val (a^k,g) = k*z.val (a,g) := by
    induction k with
    | zero => simpa using z.prop.mul (one_mem _) ha
    | succ k ih => rw [pow_succ,z.prop.mul (pow_mem ha k) ha, ih]; push_cast; ring
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
    ((hp x n).symm.trans ((h _ _ (pow_mem ha n) he).trans (hp y n)))

private lemma reconstruct {x : Par L ℂ} (c : L.IsCO) :
    ∃! f : Fin 2 → (A.rep 2).Fixed L, Scalar.restrict (P.toSymbol L f) = x := by
  obtain ⟨m,_,hm⟩ := K_basis.mem_iff.mp c.nhds
  have step : ∀ k ∈ K m, 1⁻¹ * k * 1 ∈ L := fun _ hk => by simpa using hm hk
  let f := P.es m (Par.pull 1 step x)
  have hf (i) : (f i).val ∈ (A.rep 2).Fixed L := by
    rw [Rep.mem_Fixed]
    intro l hl
    obtain ⟨n,h⟩ := (eventually_dom m l).exists
    have h' := Dom.one h.le
    have he : Par.pull _ h.2 (Par.pull 1 step x) = Par.pull _ h'.2 (Par.pull 1 step x) := by
      rw [Par.pull_pull, Par.pull_pull]
      refine Par.ext fun g a ha => ?_
      have hal : a ∈ loop L g := mem_loop.mpr (hm (K_anti h.le (mem_loop.mp ha)))
      rw [Par.pull_apply _ _ _ ha, Par.pull_apply _ _ _ ha, mul_one, mul_one, mul_one]
      exact x.prop.level hal l hl
    dsimp only [f]
    rw [← P.es_pull h, he, P.es_pull h', map_one]; rfl
  refine ⟨fun i => ⟨_, hf i⟩, par_ext c m (fun g a ha ha' => ?_), ?_⟩
  · rw [Scalar.restrict_apply _ ha]
    exact (P.symbol_es m (Par.pull 1 step x) ha').trans (by rw [Par.pull_apply _ _ _ ha',mul_one])
  · intro y hy
    change Scalar.restrict _ = x at hy
    have hy' : f = fun i => ⟨(y i).val, (A.rep 2).Fixed_anti hm (y i).property⟩ := by
      refine P.es_eq_of_symbol fun g a ha => ?_
      rw [Par.pull_apply _ _ _ ha, mul_one, ← hy]
      exact (Scalar.restrict_apply (P.toSymbol L y) (mem_loop.mpr (hm (mem_loop.mp ha)))).symm
    funext i
    have := congrArg Subtype.val (congrFun hy'.symm i)
    exact Subtype.ext this

lemma bijective_restrict_toSymbol (c : L.IsCO) :
    Bijective (Scalar.restrict ∘ₗ P.toSymbol L) :=
  (bijective_iff_existsUnique _).mpr fun _ => P.reconstruct c

end ES

end OAI.NumberTheory.Transcendence.Modularity.LLC
