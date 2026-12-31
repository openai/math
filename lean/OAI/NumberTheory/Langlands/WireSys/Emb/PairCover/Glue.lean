module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb

/-! Gluing embeddings of wire systems. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Emb

variable {C : Ac} [Tensor C] {ι : Sort*} {S : ι → WireSys C} {T U : WireSys C}

/-- Joint surjectivity even for pairs of predicates (on a given wire). -/
@[expose] def PairCover (f : ∀ i, (S i).Emb T) : Prop :=
  ∀ ⦃X⦄ (p q : T.pred X), ∃ i p' q', f i p' = p ∧ f i q' = q

variable {f : ∀ i, (S i).Emb T}

theorem PairCover.one (hf : PairCover f) {X} (p : T.pred X) : ∃ i p', f i p' = p := by
  obtain ⟨i, p', _, hp, _⟩ := hf p p
  exact ⟨i, p', hp⟩

theorem PairCover.ext (hf : PairCover f) {g h : T.Emb U}
    (e : ∀ i, g.comp (f i) = h.comp (f i)) : g = h := by
  ext X p
  obtain ⟨i, p, rfl⟩ := hf.one p
  exact congrArg (fun k => k p) (e i)

theorem PairCover.glue (hf : PairCover f) (g : ∀ i, (S i).Emb U)
    (matchOn : ∀ i j ⦃X⦄ (p : (S i).pred X) (q : (S j).pred X),
      f i p = f j q → g i p = g j q) :
    ∃ h : T.Emb U, ∀ i, h.comp (f i) = g i := by
  choose j q hj using fun X p => hf.one (X := X) p
  let h (X) (p) := g (j X p) (q X p)
  have e (i) {X} (p : (S i).pred X) : h X (f i p) = g i p :=
    matchOn _ _ _ _ (hj X _)
  refine ⟨{ app := fun {X} => h X, app_top := ?_, app_bot := ?_, app_sup := ?_,
            app_inf := ?_, app_map := ?_, app_pre := ?_, app_cyl := ?_, rk_app := ?_ },
    fun i => Emb.ext (fun p => e i p)⟩
  · intro X
    rw [← (f (j X ⊥)).app_top, e, (g _).app_top]
  · intro X
    rw [← (f (j X ⊥)).app_bot, e, (g _).app_bot]
  · intro X p q
    obtain ⟨i, p, q, rfl, rfl⟩ := hf p q
    rw [← (f i).app_sup, e, e, e, (g i).app_sup]
  · intro X p q
    obtain ⟨i, p, q, rfl, rfl⟩ := hf p q
    rw [← (f i).app_inf, e, e, e, (g i).app_inf]
  · intro X Y a p
    obtain ⟨i, p, rfl⟩ := hf.one p
    rw [← (f i).app_map, e, e, (g i).app_map]
  · intro X Y a p
    obtain ⟨i, p, rfl⟩ := hf.one p
    rw [← (f i).app_pre, e, e, (g i).app_pre]
  · intro X Y p
    obtain ⟨i, p, rfl⟩ := hf.one p
    rw [← (f i).app_cyl, e, e, (g i).app_cyl]
  · intro X p
    obtain ⟨i, p, rfl⟩ := hf.one p
    rw [e, (g i).rk_app, (f i).rk_app]

end OAI.NumberTheory.Langlands.WireSys.Emb
