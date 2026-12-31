module

public import OAI.NumberTheory.Langlands.WireSys.Act
public import OAI.NumberTheory.Langlands.WireSys.Emb.LimitLocus

/-!
# Continuous actions, fixed and stable subsystems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

namespace RightAct

variable {G : Type*} [Monoid G] (a : S.RightAct G)

theorem attainClosed_fix (s : Set G) : (a.fix s).AttainClosed := by
  intro X p hp g hg
  have h : a.fix s ≤ (a.act g).eqLocus (.id S) := fun _ _ h => h g hg
  exact (a.act g).attainClosed_eqLocus _ (hp.mono h)

instance [S.Complete] (s : Set G) : (a.fix s).sys.Complete :=
  (a.attainClosed_fix s).metricClosed.complete

theorem fix_anti : Antitone a.fix :=
  fun _ _ h _ _ hp g hg => hp g (h hg)

theorem stable_iff {U : S.Sub} : a.Stable U ↔ ∀ g, U ≤ (a.act g).comap U := Iff.rfl

variable {a} {U V : S.Sub}

theorem Stable.inf (h : a.Stable U) (k : a.Stable V) : a.Stable (U ⊓ V) :=
  fun g _ _ hp => ⟨h g hp.1, k g hp.2⟩

theorem Stable.sup (h : a.Stable U) (k : a.Stable V) : a.Stable (U ⊔ V) :=
  a.stable_iff.mpr fun g => sup_le
    (fun _ _ hp => (show U ≤ U ⊔ V from le_sup_left) (h g hp))
    (fun _ _ hp => (show V ≤ U ⊔ V from le_sup_right) (k g hp))

theorem stable_iSup {ι : Sort*} {u : ι → S.Sub} (h : ∀ i, a.Stable (u i)) :
    a.Stable (⨆ i, u i) :=
  a.stable_iff.mpr fun g => iSup_le fun i _ _ hp => le_iSup u i (h i g hp)

theorem Stable.attain (h : a.Stable U) : a.Stable U.attain :=
  a.stable_iff.mpr fun g => Sub.attain_le
    (fun _ _ hp => U.le_attain (h g hp))
    ((a.act g).attainClosed_comap U.attainClosed_attain)

theorem Stable.metricClosure (h : a.Stable U) : a.Stable U.metricClosure :=
  a.stable_iff.mpr fun g => Sub.metricClosure_le
    (fun _ _ hp => U.le_metricClosure (h g hp))
    ((a.act g).metricClosed_comap U.metricClosed_metricClosure)

variable [TopologicalSpace G]

theorem continuous_act_iff : Continuous a.act ↔ a.IsContinuous :=
  Emb.continuous_iff

theorem isContinuous_of_attain_top (hu : U.attain = ⊤)
    (h : ∀ ⦃X⦄ ⦃p : S.pred X⦄, U.mem p → Continuous fun g => a.act g p) :
    a.IsContinuous :=
  continuous_act_iff.mp (Emb.continuous_of_attain_top a.act hu h)

namespace IsContinuous

theorem continuous_act (h : a.IsContinuous) : Continuous a.act := continuous_act_iff.mpr h

theorem continuous_apply (h : a.IsContinuous) {ι : Type*} [TopologicalSpace ι]
    {g : ι → G} {p : ι → S.pred X} (hg : Continuous g) (hp : Continuous p) :
    Continuous fun i => a.act (g i) (p i) :=
  Emb.continuous_apply (h.continuous_act.comp hg) hp

theorem restrict (h : a.IsContinuous) (hs : a.Stable U) :
    (a.restrict hs).IsContinuous :=
  fun _ p => U.incl.isometry.isEmbedding.continuous_iff.mpr (h (U.incl p))

theorem comp {H : Type*} [Monoid H] [TopologicalSpace H]
    (h : a.IsContinuous) {f : H →* G} (hf : Continuous f) :
    (a.comp f).IsContinuous :=
  fun _ p => (h p).comp hf

theorem fix_closure (h : a.IsContinuous) (s : Set G) :
    a.fix (closure s) = a.fix s :=
  le_antisymm (a.fix_anti subset_closure) (fun _ p hp _ hg =>
    closure_minimal (fun g h' => hp g h') (isClosed_eq (h p) continuous_const) hg)

end IsContinuous
end RightAct

end OAI.NumberTheory.Langlands.WireSys
