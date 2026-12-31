module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry

/-!
# Viewer interpretation of the passive nulls predicate

Two steps. (1) Predicate of a direct sum respects specialization
(individual projections and inclusions jointly characterize such a predicate).
(2) Cylinder and biproduct of kernels are themselves kernels.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Guilloche
open scoped Ac
open Supply Dust

variable {ι : Type} [Fintype ι]

section
universe u
variable {K : Ac.{u}} [Tensor K]

private lemma le_of_proj (T : WireSys K) {X : ι → K} {rhs lhs : T.pred (bipro X)}
    (hyp : ∀ i, T.map (bipro.incl X i) (T.map (bipro.proj X i) rhs) ≤ lhs) :
    rhs ≤ lhs := by
  have go (s : Finset ι) : T.map (∑ i ∈ s, bipro.proj X i ≫ₐ bipro.incl X i) rhs ≤ lhs := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s h ih =>
      rw [Finset.sum_insert h]
      apply (T.map_add_le ..).trans
      refine sup_le ?_ ih
      rw [T.map_seq]
      exact hyp i
  simpa only [bipro.total, T.map_aid] using go Finset.univ

lemma sp_bipro {S T : WireSys K}
    (f : S.Spec T) (X : ι → K) (p : ∀ i, S.pred (X i)) :
    f.sp (Finset.univ.inf (fun i => S.pre (bipro.proj X i) (p i)))
      = Finset.univ.inf (fun i => T.pre (bipro.proj X i) (f.sp (p i))) := by
  let lhs := f.sp (Finset.univ.inf (fun i => S.pre (bipro.proj X i) (p i)))
  let rhs := Finset.univ.inf (fun i => T.pre (bipro.proj X i) (f.sp (p i)))
  have low (i) : T.map (bipro.incl X i) (f.sp (p i)) ≤ lhs := by
    apply f.inc
    refine Finset.le_inf (fun j _ => S.map_le_iff.mp ?_)
    rw [← S.map_seq]
    by_cases h : i = j
    · subst j; simp
    · simp [bipro.incl_proj_ne _ h]
  have done : rhs ≤ lhs := le_of_proj T fun i =>
    le_trans (T.map_mono _ (T.map_le_iff.mpr
      ((Finset.le_inf_iff.mp (le_refl rhs)) i (Finset.mem_univ i)))) (low i)
  exact le_antisymm (Finset.le_inf (fun i hi =>
    T.map_le_iff.mp (f.inc _ (S.map_le_iff.mpr (Finset.inf_le hi))))) done

private lemma ker_bipro (T : WireSys K) (Y : ι → K) {Z : K} (f : Mor Z (bipro Y)) :
    T.pre f ⊥ =
      Finset.univ.inf (fun i => T.pre (f ≫ₐ bipro.proj Y i) ⊥) := by
  refine le_antisymm (Finset.le_inf ?_) (T.map_le_iff.mp (le_of_proj T ?_))
  · intro i _
    rw [T.pre_seq]
    exact T.pre_mono _ bot_le
  · intro i
    rw [← T.map_seq _ (bipro.proj Y i)]
    exact le_trans (T.map_mono _ (T.map_le_iff.mpr (Finset.inf_le (Finset.mem_univ i)))) (T.map_bot _).le

end

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S}
  {W : WireSys B.N} {x : Tailor W} {s : g.Shop}

private lemma term (h : x.Key s) (v : x.a.View) (r : (B.script S W).Record)
    (H) (A : Badges) (hr : r.Sound) (ha : A ⊆ r.tray.badges) :
    (x.a.port v).sys.pre ((s.chart x r).term A H).down ⊥ =
      (x.special v).sp (W.op.ten.cyl _ (g.raw W r A)) := by
  rw [(x.special v).sp_cyl, ← h.ker v r A hr ha, ← Mor.pull_bot]
  let p := (x.a.port v).sys
  change p.pre ((x.wire.mul ..).inv ≫ₐ ((s.chart x r).π A ▷ₐ _)) ⊥ =
    p.map _ (p.ten.cyl _ (p.pre ((s.chart x r).π A) ⊥))
  rw [p.pre_seq, p.map_hom, p.ten.cyl_pre, p.ten.cyl_bot]

/-- Viewer interpretation of passive nulls on a column, row, etc.
  through passive specialization. -/
lemma nulls (h : x.Key s) (v : x.a.View) (r : (B.script S W).Record)
    (H) (A : ι → Badges) (hr : r.Sound) (ha : ∀ i, A i ⊆ r.tray.badges) :
    (x.port v).tag (((x.a.eye v).eval.map ((s.chart x r).terms H A).down).ker) =
      (x.special v).sp (g.nulls W r H A) := by
  let p := (x.a.port v).sys
  let X i := (g.mill r.tray).term (A i) H
  let w i := (s.chart x r).term (A i) H
  rw [← Mor.pull_bot, Foundry.nulls, sp_bipro]
  change p.pre ((x.wire.biproIso X).hom ≫ₐ bipro.map (fun i => (w i).down)) ⊥ = _
  rw [ker_bipro]
  refine Finset.inf_congr rfl fun i _ => ?_
  rw [Mor.seq_assoc, bipro.map_proj, AF.biproIso_hom_proj_seq, p.pre_seq]
  exact congrArg (p.pre _) (term h v r H _ hr (ha i))

end OAI.NumberTheory.Langlands.LatticeModifications.Guilloche
