module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Parcel
public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Cupola

/-! Scattering a normalized class along an independent proper factor -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
open AG Space

variable {k : Type} [Field k] {L X X' C Y : Space k}
    {z : pt k ⟶ L} {b : X ⟶ L} {j : X' ⟶ X} {e : X' ⟶ C} {d : ℤ}

lemma pin_square (j : X' ⟶ X) (y : pt k ⟶ Y) :
    IsPullback j (pin _ y) (pin _ y) (prod.map j (𝟙 _)) :=
  .of_bot (.id_vert _) rfl (prod.map_fst_pb j Y).flip

variable [ChowBM k] [Biv (Space k)]

lemma unpack [GradeLaw (Space k)]
    (p : BProper C.toPt) {φ : Op e} (h : φ.Homotopy d)
    {α : Op X'.toPt} (hd : α.HasDegree d) :
    ∃ β : Op C.toPt, β.HasDegree 0 ∧ β.thenAs φ rfl = α := by
  obtain ⟨β,hβ⟩ := (h.bijective.right_bijective p.rep h.rep
    (show e ≫ C.toPt = X'.toPt from rfl)).surjective α
  subst α
  refine ⟨β,?_,rfl⟩
  intro T U _ u v a s i x hx
  obtain ⟨_,_,_,t⟩ := obtain_pb e v
  have := p.rep s
  rw [sub_zero]
  apply h.reflect t
  have hm := hd (t.paste_vert s) hx
  erw [Op.thenAs_act _ _ p.rep h.rep s t rfl] at hm
  exact hm

private lemma inject {ω : Op b} {D : ℤ} (h : ω.Strong D)
    (s : IsPullback j X'.toPt b z)
    (py : BProper Y.toPt)
    (inj : Function.Injective (see (Y := Y) j)) :
    Function.Injective (Op.baseₗ (extra s Y)) := by
  intro α β eqn
  have a := (auxiliary py X).rep
  obtain ⟨α,rfl,-⟩ := h.exists_divide a rfl α
  obtain ⟨β,rfl,-⟩ := h.exists_divide a rfl β
  have t := (prod.map_fst_pb j Y).flip
  rw [Op.baseₗ_apply,Op.baseₗ_apply, Op.thenAs_base _ _ h.rep a s t rfl,
    Op.thenAs_base _ _ h.rep a s t rfl] at eqn
  have f : α = β := inj ((h.base s).cancel (a.base t) rfl eqn)
  rw [f]

/--
Scattering: given "the strand" μ (peels to a point in C, for every point), the
whole d-part over Y is spanned by its copies. X may be nonproper.
-/
lemma scatter [CycleAPI k] [IsAlgClosed k] [OpDetectAPI k]
    [Good (pt k)] [ChowPointAPI k] [GradeLaw (Space k)]
    {ω : Op b} {D : ℤ} (o : ω.Strong D)
    (s : IsPullback j X'.toPt b z) (py : BProper Y.toPt)
    (inj : Function.Injective (see (Y := Y) j))
    (pc : BProper C.toPt) {φ : Op e} (h : φ.Homotopy d)
    {μ : Op b}
    (strand : ∀ x : pt k ⟶ C, (dot x).thenAs φ rfl = μ.base s)
    (P : Submodule ℚ (Op (@prod.fst _ _ _ Y ≫ b)))
    (cover : ∀ y : pt k ⟶ Y, μ.post (pin _ y) rfl ∈ P)
    (α : Op (@prod.fst _ _ _ Y ≫ b))
    (hd : α.HasDegree d) : α ∈ P := by
  have s' := extra s Y
  have pc' : BProper (C ×ₛ Y).toPt := (auxiliary py C).comp pc
  have q := prod.map_fst_pb e Y
  have h' := h.base q
  let read : Op (C ×ₛ Y).toPt →ₗ[ℚ] Op (X' ×ₛ Y).toPt :=
    (Op.thenAsₗ rfl).flip (φ.base q)
  obtain ⟨β,bd,eqn⟩ := unpack pc' h' (hd.base s')
  suffices β ∈ (P.map (Op.baseₗ s')).comap read by
    obtain ⟨γ,g,t⟩ := this
    rwa [← inject o s py inj (t.trans eqn)]
  refine dot_span pc' _ ?_ β bd
  intro x
  rw [dot_split pc py]
  let y := x ≫ prod.snd
  refine ⟨_,cover y,?_⟩
  change (μ.post (pin _ y) rfl).base s' =
    ((dot _).post (pin _ y) rfl).thenAs (φ.base q) _
  erw [Op.post_base _ (pinProper py y X) ((auxiliary py X).rep.comp o.rep)
    s' (pin_square j y) rfl s, Op.post_thenAs _ _ (pinProper py y C) pc'.rep
    h'.rep (pin_square e y).flip _ _ (d := X'.toPt) rfl rfl,
    Op.base_base]
  erw [Op.base_id, strand]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Linear encoding for any peg represented over a fixed standard packet. -/
lemma counter [CycleAPI k] {ω : Op b} {D : ℤ} (o : ω.Strong D)
    (s : IsPullback j X'.toPt b z) (py : BProper Y.toPt)
    (inj : Function.Injective (see (Y := Y) j)) (μ : Op b) :
    ∃ f : Op Y.toPt →ₗ[ℚ] Op (@prod.fst _ _ _ Y ≫ b),
      ∀ ν : Op b, μ.base s = ν.base s →
        ∀ y : pt k ⟶ Y, f (dot y) = ν.post (pin _ y) rfl := by
  have t := (prod.isPullback X Y).flip
  refine ⟨(Op.thenAsₗ rfl μ).comp (Op.baseₗ t), ?_⟩
  intro ν h y
  have u : IsPullback X.toPt (pin X y) y prod.snd := .of_bot (.id_vert _) rfl t
  change μ.thenAs ((dot y).base t) _ = _
  rw [dot, Op.post_base _ (properDot py y) py.rep t u (r := 𝟙 X) rfl (.id_vert _),
    Op.unit_base,
    Op.thenAs_post μ _ o.rep (pinProper py y X) (auxiliary py X).rep _ _
      (Category.id_comp _) rfl,
    Op.thenAs_unit _ o.rep]
  apply inject o s py inj
  simp only [Op.baseₗ_apply, Op.post_base _ (pinProper py y X)
    ((auxiliary py X).rep.comp o.rep) (extra s Y) (pin_square j y) (r := X'.toPt) rfl s,h]

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
