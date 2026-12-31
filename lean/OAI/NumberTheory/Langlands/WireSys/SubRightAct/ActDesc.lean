module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActOrder
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Action on invariants

For a surjective hom `f : G →* H`, the right adjoint to precomposition
`b ↦ b.comp f` on subactions. On kernel invariants of a G-subaction,
take the induced H-action.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open Function

variable {C : Ac} [Tensor C] {S : WireSys C}
variable {G H : Type*} [Group G] [Group H] {X : C}
variable (a : S.SubRightAct G) (f : G →* H)

theorem eval_fix_ker_eq {p : S.pred X} (hp : (a.fix f.ker).mem p)
    {g g' : G} (h : f g = f g') :
    a.eval g p = a.eval g' p := by
  have hmem : g / g' ∈ f.ker := by simp [h]
  rw [← div_mul_cancel g g', eval_mul, (a.mem_fix.mp hp).2 _ hmem]

theorem eval_mem_fix_ker {p : S.pred X} (hp : (a.fix f.ker).mem p)
    (g : G) : (a.fix f.ker).mem (a.eval g p) := by
  rw [mem_fix]
  refine ⟨a.eval_mem .., fun x (hx : f x = 1) => ?_⟩
  rw [← eval_mul]
  exact a.eval_fix_ker_eq f hp (by rw [map_mul, hx, mul_one])

variable (hf : Surjective f) (h : H)

include hf in
private theorem exists_emb :
    ∃ e : (a.fix f.ker).sys.Emb (a.fix f.ker).sys, ∀ g, f g = h →
      ∀ ⦃X⦄ (p : (a.fix f.ker).sys.pred X),
      (a.fix f.ker).incl (e p) = a.eval g ((a.fix f.ker).incl p) := by
  obtain ⟨g, rfl⟩ := hf h
  let U := a.fix f.ker
  let e := a.sub.incl.comp ((a.action.act g).comp (Sub.inclusion (a.fix_le f.ker)))
  have he {X} (p : U.sys.pred X) : e p = a.eval g (U.incl p) :=
    (a.eval_incl g (Sub.inclusion (a.fix_le f.ker) p)).symm
  refine ⟨U.lift e ?_, ?_⟩
  · intro X p
    rw [he]
    exact a.eval_mem_fix_ker f (U.incl_mem p) g
  · intro g' hg' X p
    exact (he p).trans (a.eval_fix_ker_eq f (U.incl_mem p) hg'.symm)

include hf in
theorem exists_action :
    ∃ b : (a.fix f.ker).sys.RightAct H, ∀ g ⦃X⦄ (p : (a.fix f.ker).sys.pred X),
      (a.fix f.ker).incl (b.act (f g) p) = a.eval g ((a.fix f.ker).incl p) := by
  choose e he using exists_emb a f hf
  refine ⟨⟨e, ?_, ?_⟩, fun g => he _ g rfl⟩
  · refine Emb.ext fun p => (a.fix _).incl.injective ?_
    rw [he 1 1 (map_one f)]
    exact a.eval_one (a.fix_le _ ((a.fix _).incl_mem p))
  · rintro h h'
    obtain ⟨g, rfl⟩ := hf h
    obtain ⟨g', rfl⟩ := hf h'
    refine Emb.ext fun p => (a.fix _).incl.injective ?_
    rw [he _ _ (map_mul f g g'), Emb.comp_app, he _ g' rfl, he _ g rfl, eval_mul]

/-- Action on invariants. -/
@[instance_reducible] def desc (hf : Surjective f) : S.SubRightAct H :=
  ⟨a.fix f.ker, (exists_action a f hf).choose⟩

@[simp] theorem sub_desc : (a.desc f hf).sub = a.fix f.ker := rfl

theorem eval_desc (g : G) {p : S.pred X} (hp : (a.fix f.ker).mem p) :
    (a.desc f hf).eval (f g) p = a.eval g p := by
  rw [eval_of_mem _ _ (show (a.desc f hf).sub.mem p from hp)]
  exact (exists_action a f hf).choose_spec g ⟨p, hp⟩

theorem comp_desc_le : (a.desc f hf).comp f ≤ a :=
  ⟨a.fix_le _, fun g _ _ hp => a.eval_desc f hf g hp⟩

theorem le_desc_iff (b : S.SubRightAct H) :
    b ≤ a.desc f hf ↔ b.comp f ≤ a := by
  refine ⟨fun h => (comp_mono f h).trans (a.comp_desc_le f hf), fun h => ?_⟩
  have hs : b.sub ≤ a.fix f.ker := by
    intro X p hp
    refine a.mem_fix.mpr ⟨h.1 hp, fun g (hg : f g = 1) => ?_⟩
    rw [← h.2 g hp, eval_comp, hg, eval_one _ hp]
  refine ⟨hs, ?_⟩
  intro k X p hp
  obtain ⟨g, rfl⟩ := hf k
  rw [a.eval_desc _ _ _ (hs hp)]
  exact h.2 g hp

theorem desc_comp (b : S.SubRightAct H) : (b.comp f).desc f hf = b :=
  le_antisymm ((comp_le_comp_iff f hf).mp (comp_desc_le ..)) ((le_desc_iff ..).mpr le_rfl)

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
