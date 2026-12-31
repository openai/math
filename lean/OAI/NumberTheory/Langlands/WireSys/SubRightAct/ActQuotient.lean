module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActDesc

/-! Quotient actions as a predicate. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open Function

variable {C : Ac} [Tensor C] {S : WireSys C}
variable {G H K : Type*} [Group G] [Group H] [Group K] {X : C}

/-- b is the induced action on kernel invariants of a. -/
structure QuotientAction (a : S.SubRightAct G) (b : S.SubRightAct H) (f : G →* H) :
    Prop where
  surjective : Surjective f
  comp_le : b.comp f ≤ a
  fix_ker : a.fix f.ker = b.sub

theorem quotientAction_desc (a : S.SubRightAct G) (f : G →* H) (hf : Surjective f) :
    a.QuotientAction (a.desc f hf) f :=
  ⟨hf, comp_desc_le .., rfl⟩

namespace QuotientAction

variable {a : S.SubRightAct G} {b : S.SubRightAct H} {c : S.SubRightAct K}
    {f : G →* H} {g : H →* K}

theorem sub_le (h : a.QuotientAction b f) : b.sub ≤ a.sub :=
  sub_mono h.comp_le

theorem eval (h : a.QuotientAction b f) (z : G) {p : S.pred X} (hp : b.sub.mem p) :
    a.eval z p = b.eval (f z) p :=
  (h.comp_le.2 z hp).symm

theorem eq_desc (h : a.QuotientAction b f) : b = a.desc f h.surjective := by
  have hl : b ≤ a.desc f h.surjective := (le_desc_iff ..).mpr h.comp_le
  exact ext h.fix_ker.symm hl.2

theorem le_iff (h : a.QuotientAction b f) (b' : S.SubRightAct H) :
    b' ≤ b ↔ b'.comp f ≤ a := by
  rw [h.eq_desc, le_desc_iff]

theorem of_le_iff (hf : Surjective f)
    (h : ∀ b' : S.SubRightAct H, b' ≤ b ↔ b'.comp f ≤ a) :
    a.QuotientAction b f := by
  have e : b = a.desc f hf := by
    rw [le_antisymm_iff, le_desc_iff, h, ← h b]
    exact ⟨le_rfl, comp_desc_le ..⟩
  exact e.symm ▸ a.quotientAction_desc f hf

theorem id (a : S.SubRightAct G) : a.QuotientAction a (.id G) :=
  of_le_iff surjective_id (fun _ => Iff.rfl)

theorem trans (hf : a.QuotientAction b f) (hg : b.QuotientAction c g) :
    a.QuotientAction c (g.comp f) :=
  of_le_iff (hg.surjective.comp hf.surjective) (fun _ =>
    (hg.le_iff _).trans (hf.le_iff _))

theorem cancel (hf : a.QuotientAction b f)
    (hfg : a.QuotientAction c (g.comp f)) :
    b.QuotientAction c g :=
  of_le_iff (by
    intro z
    obtain ⟨z, rfl⟩ := hfg.surjective z
    exact ⟨f z, rfl⟩) (fun c₀ => (hfg.le_iff _).trans (hf.le_iff (c₀.comp g)).symm)

theorem fix_preimage (hf : a.QuotientAction b f) (s : Set H) (hs : 1 ∈ s) :
    a.fix (f ⁻¹' s) = b.fix s := by
  ext X p
  rw [mem_fix, mem_fix]
  constructor
  · rintro ⟨hp, he⟩
    have hb : b.sub.mem p := by
      rw [← hf.fix_ker, mem_fix]
      exact ⟨hp, fun z (hz : f z = 1) => he z (show f z ∈ s by rwa [hz])⟩
    refine ⟨hb, fun z hz => ?_⟩
    obtain ⟨z, rfl⟩ := hf.surjective z
    exact (hf.eval z hb).symm.trans (he z hz)
  · rintro ⟨hp, he⟩
    exact ⟨hf.sub_le hp, fun z hz => (hf.eval z hp).trans (he _ hz)⟩

theorem eq_comp_of_injective (hf : a.QuotientAction b f) (hi : Injective f) :
    a = b.comp f := by
  have e : b.sub = a.sub := by
    refine le_antisymm hf.sub_le ?_
    rw [← hf.fix_ker]
    intro X p hp
    rw [mem_fix]
    refine ⟨hp, fun z (hz : f z = 1) => ?_⟩
    rw [hi (hz.trans (map_one f).symm), eval_one _ hp]
  exact (ext e hf.comp_le.2).symm

end QuotientAction
end OAI.NumberTheory.Langlands.WireSys.SubRightAct
