module

public import OAI.NumberTheory.Langlands.OfCategory
public import OAI.NumberTheory.Langlands.RawPP.Free
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# Subobject systems detect exactness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

universe u
variable {C D : Ac.{u}} [Abel C] [Abel D]

theorem PP.ofCategory_free (C : Ac) [Abel C] : (PP.ofCategory C).Free := by
  intro X (p : Sb X)
  refine ⟨_, _, aid X, p.incl, ?_⟩
  change (aid X).pull (p.incl.push ⊤) = p
  rw [Mor.aid_pull, Mor.push_top, Sb.range_incl]

def AF.Exact.hom {F : AF C D} (hf : F.Exact) : (PP.ofCategory C).Hom F.pp where
  app := F.sub
  app_top := F.sub_top
  app_bot := F.sub_bot
  app_sup := hf.sub_sup
  app_inf := hf.sub_inf
  app_map := hf.sub_push
  app_pre := hf.sub_pull

omit [Abel C] in
private theorem short_iff (F : AF C D) {X Y Z : C} (f : Mor X Y) (g : Mor Y Z) :
    ShortExactA (F.map f) (F.map g) ↔
      F.pp.pre f ⊥ = ⊥ ∧ F.pp.map f ⊤ = F.pp.pre g ⊥ ∧ F.pp.map g ⊤ = ⊤ := by
  change _ ↔ (F.map f).pull ⊥ = ⊥ ∧ (F.map f).push ⊤ = (F.map g).pull ⊥ ∧
    (F.map g).push ⊤ = ⊤
  rw [Mor.pull_bot, Mor.pull_bot, Mor.push_top, Mor.push_top,
    ← Mor.monic_iff_ker, ← Mor.epic_iff_range, ← ExactA.iff_range]
  exact ⟨fun h => ⟨h.monic,h.exact,h.epic⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem AF.exact_of_hom (F : AF C D) (h : (PP.ofCategory C).Hom F.pp) : F.Exact := by
  change (AF.id C).pp.Hom F.pp at h
  intro X Y Z f g e
  obtain ⟨h₁,h₂,h₃⟩ := (short_iff (AF.id C) f g).mp e
  rw [short_iff]
  exact ⟨by simpa using congrArg h.app h₁, by simpa using congrArg h.app h₂,
    by simpa using congrArg h.app h₃⟩

theorem AF.exact_iff_hom (F : AF C D) :
    F.Exact ↔ Nonempty ((PP.ofCategory C).Hom F.pp) :=
  ⟨fun h => ⟨h.hom⟩, fun ⟨h⟩ => F.exact_of_hom h⟩

end OAI.NumberTheory.Langlands
