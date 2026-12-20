module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Kit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Test Read Ctx Request)

namespace Reel

/-- Port occurrence in another reel: on the same clock, configuration
extended along a label surjection. -/
def Inlet (x : Reel C Ω α) (y : Reel C Ω' β) (f : β → α) : Prop :=
  ∃ g : Ω' → Ω, Function.Surjective g ∧ f ∘ y.port = x.port ∘ g ∧
    ∀ s, ∃ T, (y.shot s).cfg = pull g (x.shot s).cfg + T

variable {x : Reel C Ω α} {y : Reel C Ω' β} {f : β → α}

lemma Inlet.trans {Ω'' γ : Type} {z : Reel C Ω'' γ} {g : γ → β}
    (h : Inlet x y f) (k : Inlet y z g) : Inlet x z (f ∘ g) := by
  obtain ⟨e,s,p,q⟩ := h
  obtain ⟨e',s',p',q'⟩ := k
  refine ⟨e ∘ e',s.comp s',by rw [Function.comp_assoc,p',← Function.comp_assoc,p]; rfl,
    fun t => ?_⟩
  obtain ⟨T,a⟩ := q t
  obtain ⟨U,b⟩ := q' t
  exact ⟨pull e' T + U,by rw [b,a,map_add,pull_pull,add_assoc]⟩

lemma Iso.inlet {e E} (i : x.Iso y e E) : Inlet y x e :=
  ⟨E,E.surjective,i.port, fun s => ⟨0,by rw [add_zero,i.shot]; rfl⟩⟩

lemma inlet_left [Nonempty Ω'] : Inlet x (x.prod y) Prod.fst :=
  ⟨Prod.fst, Prod.fst_surjective, rfl, fun _ => ⟨_,rfl⟩⟩

lemma inlet_pi {I : Type} [Fintype I] {Ω α : I → Type} [∀ i, Nonempty (Ω i)]
    {x : ∀ i, Reel C (Ω i) (α i)} (i : I) :
    Inlet (x i) (pi x) (proj i) := by
  classical
  refine ⟨proj i, ?_, rfl, fun s => ?_⟩
  · intro a
    obtain ⟨r⟩ := (inferInstance : Nonempty (∀ i, Ω i))
    exact ⟨Function.update r i a,Function.update_self ..⟩
  · rw [pi_cfg, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact ⟨_,rfl⟩

end Reel

namespace Kit

variable {k : Kit C}

/-- A rig component appears at its start. -/
lemma rig_inlet (c : Ctx k.flow) (s) (i) :
    Reel.Inlet ((item c i).reel.placeAt (s i)) (rig c s) (c.sym i) :=
  (Reel.inlet_pi i).trans (rig_iso c s).inlet

lemma rig_zero_inlet (c : Ctx k.flow) (i) :
    Reel.Inlet (item c i).reel (rig c 0) (c.sym i) := by
  simpa using rig_inlet c 0 i

variable [Finite Ω] [Nonempty Ω]
variable {x : Reel C Ω α}

/-- Promote a ready reel to a desk. -/
abbrev desk (k : Kit C) (hx : x.Ready) : Desk k.setup α :=
  k.box hx.box

/-- Carry and wall conditions used in grading. -/
structure Traffic (k : Kit C) : Prop where
  inlet {Ω Ω' α β : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
    {x : Reel C Ω α} {y : Reel C Ω' β}
    (hx : x.Ready) (hy : y.Ready) {f : β → α} (h : x.Inlet y f) :
    (k.desk hx).Carries id (k.desk hy) f
  residual {Ω α β : Type} [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}
    (hx : x.Ready) (f : α → β) :
    (k.desk hx).Carries id (k.desk (hx.residual f)) id ∧
      (k.desk (hx.residual f)).Vanish f
  flight {Ω α β : Type} [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}
    (hx : x.Ready) {f : α → β} (hf : Function.Surjective f)
    {T : Config S K α} (hT : T.Good) :
    (k.desk hx).Carries f (k.desk (hx.flight hf hT)) id

end Kit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
