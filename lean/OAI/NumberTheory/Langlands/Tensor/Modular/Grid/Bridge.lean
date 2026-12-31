module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Grid.Batch.Pack
public import OAI.NumberTheory.Langlands.Tensor.Modular.Grid.Coarsen
import OAI.NumberTheory.Langlands.Tensor.Trans

/-!
# Blocked witnesses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Modular.Grid

variable {K : Type} [Field K]

open Filter

variable {X α β : Type} [Finite X] [Finite α] [Finite β]

private theorem fin_boolean (A : Format X α) (B : Format X β) :
    {g : Gates B A K | g.Boolean}.Finite := by
  let S : Set K := {0, 1}
  have : Finite S := (Set.finite_singleton 1 |>.insert (0 : K)).to_subtype
  let T := {g : Gates B A K | g.Boolean}
  let f (g : T) (x a b) : S := ⟨g.val x a b, g.property x a b⟩
  have inj : Function.Injective f := by
    intro g h eq
    apply Subtype.ext
    exact Gates.ext fun x a b => congrArg Subtype.val (congrFun (congrFun (congrFun eq x) a) b)
  exact Set.finite_coe_iff.mp (Finite.of_injective f inj)

private def bool (A : Format X α) (B : Format X β) (cap : ℕ) : Library K A B where
  cap
  permits _ := {g | g.Boolean}
  finite _ := fin_boolean _ _
  integral _ _ h x a b := by
    rcases h x a b with e|e
    · rw [e]; exact isIntegral_zero
    · rw [e]; exact isIntegral_one

variable {A : Format X α} {B : Format X β} {t : α → K} {u : β → K}

theorem Strong.blocked (h : Strong A t B u) : Blocked A t B u := by
  intro c hc ε he b
  obtain ⟨r, N, hr, ok⟩ := h c hc ε he
  let M := N+1
  refine ⟨r, bool A B (max b (M+M) + M), hr, ?_⟩
  filter_upwards [eventually_ge_atTop M] with n hn χ fine
  obtain ⟨p, coarse, size⟩ := Coarsen.batch (Nat.succ_pos _) hn fine
  have : Nonempty p.J := ⟨(p.pack.symm ⟨N, hn⟩).1⟩
  have make := ok p.J p.size (fun j => Nat.le_trans (Nat.le_succ _) (size j).1)
  rw [p.size_sum_real] at make
  obtain ⟨ι, _, v, z, hv, hz, hs, err⟩ := make
  refine ⟨ι, inferInstance, fun i a => v i (p.slice a), z, fun i => ?_, hz, hs, fun a => ?_⟩
  · obtain ⟨f, hf, eq⟩ := hv i
    choose g hg he using hf
    refine ⟨p, g, coarse, fun j => (size j).2, hg, fun a => ?_⟩
    simp [eq, tpi, finprod_eq_prod_of_fintype, he]
  · rw [p.slice_pow]
    simpa only [tpi, finprod_eq_prod_of_fintype] using err (p.slice a)

variable [NumberField K]

private theorem flatten (L : Library K A B) (u : β → K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (χ : Fin n → Fin n), ∀ v ∈ L.palette u χ,
      ∃ g : Gates (B.pow n) (A.pow n) K,
        g.Bounded (C*n) ∧ g.apply (tpow u n) = v := by
  have : ∀ m, Finite (L.permits m) := fun m => (L.finite m).to_subtype
  let coeff : (Σ m : Fin (L.cap+1),
      L.permits m × X × (Fin m.val → α) × (Fin m.val → β)) → K
    | ⟨_, g, x, a, b⟩ => g.val x a b
  have int : ∀ i, IsIntegral ℤ (coeff i) := by
    rintro ⟨m, g, x, a, b⟩
    exact L.integral _ _ g.property x a b
  obtain ⟨C, hc, bits⟩ := exists_bits coeff int
  refine ⟨C, hc, ?_⟩
  rintro n χ v ⟨p, g, _, cap, hg, eq⟩
  exact ⟨p.glue g, p.glue_bound g hc
    (fun j x a b => bits ⟨⟨_, Nat.lt_succ_iff.mpr (cap j)⟩, ⟨_, hg j⟩, x, a, b⟩),
    funext fun a => (p.glue_apply g u a).trans (eq a).symm⟩

variable [Nonempty X]

theorem Blocked.relation (h : Blocked A t B u) : Relation A t B u := by
  intro c hc ε he
  obtain ⟨r, L, hr, ok⟩ := h c hc ε he 1
  obtain ⟨C, hC, flat⟩ := flatten L u
  refine ⟨r+C, by positivity, ?_⟩
  filter_upwards [ok] with n hn
  have fine : Fine (id : Fin n → Fin n) 1 := by
    intro i
    simp [Nat.card_eq_fintype_card]
  obtain ⟨ι, _, v, z, hv, hz, hs, err⟩ := hn id fine
  choose g hg he using fun i => flat id _ (hv i)
  rw [approx_iff, add_mul]
  refine ⟨ι, inferInstance, fun i => (g i).scale (z i), hs,
    fun i => (hg i).scale (by positivity) (hz i), ?_⟩
  simpa [Gates.scale_apply, he] using err

end OAI.NumberTheory.Langlands.Tensor.Modular.Grid
