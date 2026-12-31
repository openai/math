module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Lift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic

/-! # Lifting by stability under amplifications -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame

open Shadow
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} {P : Pool W.Live} {d : Model k P} (F : W.Frame d)

/-- Predicate is invariant under cylinder extensions preserving the pool value. -/
@[expose] def Invariant (Q : (w : P.Word) → Mor w.obj w.obj → Prop) : Prop :=
  ∀ (w v : P.Word) (Y : W.C) (e : IsoA (w.obj ⊗ₒ Y) v.obj),
    0 < W.size Y → W.score.Clear e.hom →
    (∀ f, F.put w f = F.put v (e.inv ≫ₐ f ▷ₐ Y ≫ₐ e.hom)) →
    ∀ f, Q w f ↔ Q v (e.inv ≫ₐ f ▷ₐ Y ≫ₐ e.hom)

variable {F} [W.Laws]

theorem Sound.invariant (H : F.Sound) {Q} (h : F.Invariant Q)
    {w v : P.Word} {f g} (he : F.put w f = F.put v g) : Q w f ↔ Q v g := by
  classical
  obtain ⟨u,hu⟩ := P.exists_word (w.rows ∪ v.rows)
  obtain ⟨_,e,pos,ce,k⟩ := H.extend w u (hu ▸ Finset.subset_union_left)
  obtain ⟨_,e',pos',ce',k'⟩ := H.extend v u (hu ▸ Finset.subset_union_right)
  have b := H.inj u (((k f).symm.trans he).trans (k' g))
  rw [h _ _ _ e pos ce k, h v _ _ e' pos' ce' k', b]

universe u
variable {α : Sort u}

/-- Lift through an invariant relation, e.g. “if f is rational,
the measurement on f equals x”. -/
theorem Sound.lift_rel (H : F.Sound)
    (Q : (w : P.Word) → Mor w.obj w.obj → α → Prop)
    (ψ : (w : P.Word) → Mor w.obj w.obj → α)
    (hQ : ∀ x, F.Invariant (fun w f => Q w f x)) (hψ : ∀ w f, Q w f (ψ w f))
    (w f) :
    Q w f (F.lift ψ (F.put w f)) := by
  obtain ⟨v,g,hg,k⟩ := lift_exists.{u} F ⟨w,f,rfl⟩
  rw [k ψ]
  exact (H.invariant (hQ _) hg).mp (hψ ..)

/-- Special case: measurement itself invariant. -/
theorem Sound.lift_eq (H : F.Sound)
    (ψ : (w : P.Word) → Mor w.obj w.obj → α)
    (h : ∀ (w v : P.Word) (Y : W.C) (e : IsoA (w.obj ⊗ₒ Y) v.obj),
      0 < W.size Y → W.score.Clear e.hom →
      (∀ f, F.put w f = F.put v (e.inv ≫ₐ f ▷ₐ Y ≫ₐ e.hom)) →
      ∀ f, ψ w f = ψ v (e.inv ≫ₐ f ▷ₐ Y ≫ₐ e.hom))
    (w f) : F.lift ψ (F.put w f) = ψ w f := by
  apply H.lift_rel (fun u g x => x = ψ u g) ψ _ (fun _ _ => rfl)
  intro x u v Y e p c k g
  dsimp only
  rw [h u v Y e p c k]

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame
