module

public import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost

/-!
# Amplifying cuts at a lamp
The action of wires on cuts at a good lamp is exact.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable {B : Bench} {p : Lamp B} {X Y Z : B.N}

structure Lamp.Bright (p : Lamp B) : Prop where
  rich : p.eye.Rich

theorem Lamp.Good.bright (g : p.Good) : p.Bright := ⟨g.rich⟩

namespace Lamp.Bright

variable (g : p.Bright)
include g

private theorem wr_range_mono {a : Mor (p.eval Y) (p.eval X)}
    {b : Mor (p.eval Z) (p.eval X)}
    (h : a.range ≤ b.range) (E : B.N) :
    (p.eye.active.wr a E).range ≤ (p.eye.active.wr b E).range := by
  obtain ⟨t,rfl⟩ := g.rich.factor a b h
  rw [Active.wr_seq, Mor.range_seq]
  apply Mor.push_le_range

theorem wr_range (a : Mor (p.eval Y) (p.eval X)) (E : B.N) :
    p.wr a.range E = (p.eye.active.wr a E).range := by
  let h := g.rich.range a.range
  rw [Lamp.wr, dite_eq_left h, Bench.Eye.map_wr]
  exact le_antisymm (wr_range_mono g h.choose_spec.le E) (wr_range_mono g h.choose_spec.ge E)

theorem wr_mono {S T : p.Cut X} (h : S ≤ T) (E : B.N) :
    p.wr S E ≤ p.wr T E := by
  obtain ⟨a,rfl⟩ := g.rich.range S
  obtain ⟨b,rfl⟩ := g.rich.range T
  rw [g.wr_range, g.wr_range]
  exact wr_range_mono g h E

theorem wr_bot (X E : B.N) : p.wr (⊥ : p.Cut X) E = ⊥ := by
  simpa using g.wr_range (0 : Mor (p.eval X) (p.eval X)) E

theorem wr_top (X E : B.N) : p.wr (⊤ : p.Cut X) E = ⊤ := by
  simpa only [Active.wr_aid, Mor.range_aid] using g.wr_range (aid (p.eval X)) E

theorem len_wr (S : p.Cut X) (E : B.N) :
    (len p.C).sb (p.wr S E) = (len p.C).sb S * B.rank E := by
  obtain ⟨a,rfl⟩ := g.rich.range S
  rw [g.wr_range]
  exact p.eye.rk_wr ..

theorem wr_push (S : p.Cut X) (a : Mor (p.eval X) (p.eval Y)) (E : B.N) :
    p.wr (a.push S) E = (p.eye.active.wr a E).push (p.wr S E) := by
  obtain ⟨b,rfl⟩ := g.rich.range S
  rw [g.wr_range, ← Mor.range_seq, g.wr_range, Active.wr_seq, Mor.range_seq]

theorem wr_ker (a : Mor (p.eval X) (p.eval Y)) (E : B.N) :
    p.wr a.ker E = (p.eye.active.wr a E).ker := by
  apply (len_faithful p.C).sb_eq
  · rw [← Mor.pull_bot (p.eye.active.wr a E), ← Mor.push_le_iff, ← g.wr_push,
      Mor.push_ker, g.wr_bot]
  · apply add_right_cancel (b := (len p.C).rk (p.eye.active.wr a E))
    rw [Length.ker_add_rk, g.len_wr, p.eye.rk_wr, ← add_mul, Length.ker_add_rk]
    rw [p.eye.len_eval, p.eye.len_eval, Bench.rank_tensor, mul_assoc]

theorem isKer (S : p.Cut X) : ∃ a : Mor (p.eval X) (p.eval X), a.ker = S := by
  obtain ⟨a,h⟩ := g.rich.rows S S.proj
  exact ⟨_, h.trans S.ker_proj⟩

theorem wr_pull (T : p.Cut Y) (a : Mor (p.eval X) (p.eval Y)) (E : B.N) :
    p.wr (a.pull T) E = (p.eye.active.wr a E).pull (p.wr T E) := by
  obtain ⟨b,rfl⟩ := g.isKer T
  rw [g.wr_ker, ← Mor.ker_seq, g.wr_ker, Active.wr_seq, Mor.ker_seq]

theorem wr_inf (S T : p.Cut X) (E : B.N) : p.wr (S ⊓ T) E = p.wr S E ⊓ p.wr T E := by
  obtain ⟨a,rfl⟩ := g.rich.range T
  rw [g.wr_range, ← Mor.push_pull, g.wr_push, g.wr_pull, Mor.push_pull]

theorem wr_sup (S T : p.Cut X) (E : B.N) : p.wr (S ⊔ T) E = p.wr S E ⊔ p.wr T E := by
  obtain ⟨a,rfl⟩ := g.isKer T
  rw [g.wr_ker, ← Mor.pull_push, g.wr_pull, g.wr_push, Mor.pull_push]

theorem wr_range_map (f : B.Arr Y X) (E : B.N) :
    p.wr (p.eye.map f).range E = (p.eye.map (B.A.wr f E)).range := by
  rw [Bench.Eye.map_wr, g.wr_range]

theorem wr_unit (S : p.Cut X) :
    (p.eval.map (tRUnit X).hom).push (p.wr S (tUnit B.N)) = S := by
  obtain ⟨a,rfl⟩ := g.rich.range S
  rw [g.wr_range, ← Mor.range_seq, Active.wr_unit]
  exact (p.eval.iso (tRUnit X)).hom_epic.range_seq _

theorem wr_assoc (S : p.Cut X) (Y Z : B.N) :
    (p.eval.map (tAssoc X Y Z).hom).push (p.wr (p.wr S Y) Z) = p.wr S (Y ⊗ₒ Z) := by
  obtain ⟨a,rfl⟩ := g.rich.range S
  rw [g.wr_range, g.wr_range, g.wr_range, ← Mor.range_seq, Active.wr_assoc]
  exact (p.eval.iso (tAssoc X Y Z)).hom_epic.range_seq _

theorem wr_natural (S : p.Cut X) (f : Mor Y Z) :
    (p.eval.map (X ◁ₐ f)).push (p.wr S Y) ≤ p.wr S Z := by
  obtain ⟨a,rfl⟩ := g.rich.range S
  rw [g.wr_range, g.wr_range, ← Mor.range_seq, Active.wr_natural, Mor.range_seq]
  apply Mor.push_le_range

end Lamp.Bright

namespace Lamp.Good

variable (g : p.Good)
include g

theorem deep_wr (X E : B.N) :
    p.deep (p.eval (X ⊗ₒ E)) = p.wr (p.deep (p.eval X)) E := by
  rw [deep, deep, g.wr, g.bright.wr_range]

end Lamp.Good

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
