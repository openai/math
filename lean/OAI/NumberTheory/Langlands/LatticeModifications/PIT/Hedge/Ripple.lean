module

public import OAI.NumberTheory.Langlands.LatticeModifications.ResizeSpray
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender

/-!
# Seed isos
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge

open _root_.CategoryTheory Filter DG

variable {I : Type} {M : Machine I} {H : Hedge M} {ν : ∀ i, (M.bench i).S.Move}
  {D : Type} [AddCommGroup D] {eff : D → Prop}
  {C : Type} [Category.{0} C] [Preadditive C]
  {X : (H.grove.seeds eff).Rep C}

theorem ripple (p : H.Spray ν) (h : H.Twirls H ν) (t : H.grove.Tender X) :
    let Y := X.pre (h.seeds eff)
    ∃ u : Dust M H.st.U → ∀ x, X.obj x ≅ Y.obj x, ∀ x y (e : (H.grove.seeds eff).edge x y),
      ∀ᶠ d in atTop, X.map e ≫ (u d y).hom = (u d x).hom ≫ Y.map e := by
  intro Y
  let F d (x : (H.grove.seeds eff).Obj) : (H.grove.seeds eff).edge x x :=
    .horizontal (p.f d _) _
  let B d (x : (H.grove.seeds eff).Obj) : (H.grove.seeds eff).edge x x :=
    .horizontal (p.b d _) _
  have inv {x} (a b : (H.grove.seeds eff).edge x x)
      (h : (H.grove.shoot _ a).seq (H.grove.shoot _ b) = .id _ _) :
      X.map a ≫ X.map b = 𝟙 _ :=
    t.eq (t.seq (t.stroke _) (t.stroke _)) t.id (by rw [h])
  refine ⟨fun d x => ⟨X.map (F d x), X.map (B d x),
    inv _ _ (p.fb ..), inv _ _ (p.bf ..)⟩, fun x y e => ?_⟩
  suffices m : ∀ᶠ d in atTop,
      ((H.grove.shoot _ e).seq (H.grove.shoot _ (F d y))).Same H.st.U
        ((H.grove.shoot _ (F d x)).seq (H.grove.shoot _ ((h.seeds eff).map e))) from
    m.mono fun d z => t.eq (t.seq (t.stroke e) (t.stroke (F d y)))
      (t.seq (t.stroke (F d x)) (t.stroke ((h.seeds eff).map e))) z
  cases e with
  | horizontal e => exact p.twist e
  | vertical v =>
    refine .of_forall fun d => ?_
    change ((Shoot.id M _).seq (p.f d _).shoot).Same _ ((p.f d _).shoot.seq (.id M _))
    rw [Shoot.id_seq, Shoot.seq_id]

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge
