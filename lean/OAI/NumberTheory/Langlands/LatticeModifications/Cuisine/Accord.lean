module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage
public import OAI.NumberTheory.Langlands.ULPlan.Complete

/-!
# Earning along arrows

The algebra common to bare and paid tests, on batches supporting
the recipe assembly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply
open scoped Ac

namespace Pocket

variable {C : Ac} [Abel C] {X Y : C}

lemma take_monic (p : Bool) (S : Sb X) : (take p S).insert.Monic := by
  cases p
  · rw [Mor.monic_iff_ker]; exact Mor.ker_aid _
  · exact S.incl_monic

lemma take_range (p : Bool) (S : Sb X) (h : p = false → S = ⊤) :
    (take p S).insert.range = S := by
  cases p
  · rw [h rfl]; exact Mor.range_aid _
  · exact S.range_incl

lemma takeMap_insert (p : Bool) {S : Sb X} {T : Sb Y} {f : Mor X Y}
    (h : f.push S ≤ T) :
    takeMap p S T f ≫ₐ (take p T).insert = (take p S).insert ≫ₐ f := by
  cases p
  · exact (Mor.seq_aid f).trans (Mor.aid_seq f).symm
  · refine Classical.epsilon_spec (p := fun g => g ≫ₐ T.incl = S.incl ≫ₐ f)
      (T.incl_monic.exists_lift _ ?_)
    simpa [Mor.range_seq]

end Pocket

namespace Wage

variable {I : Type} {M : Machine I} [Serre.Available.{0}] {U : UFrame I} {p : Lamps M}
variable {Z : Type} [GeneralizedBooleanAlgebra Z]
variable (w : Wage U p Z)


/-- Endpoint supports the assemblies. -/
def Full (x : Qty) (a : Batch M.N) :=
  ∃ μ, ∀ z, Assembly z (w.recipe.k x a) μ (w.recipe.total z x a).β

/-- Arrow across endpoint assemblies and cuts. This does not presuppose a tape. -/
structure Accord (x : Qty) (b : ℚ) (x' : Qty) (b' : ℚ) {a a'}
    (f : Mor (meal U p a) (meal U p a')) : Prop where
  src : w.Full x a
  tgt : w.Full x' a'
  sends : ∀ z, f.push (w.recipe.k x a z) ≤ w.recipe.k x' a' z
  carries : f.push (w.cut x b a) ≤ w.cut x' b' a'

def acts (z : Z) (x x' : Qty) {a a'} (f : Mor (meal U p a) (meal U p a')) :
    Mor (w.recipe.total z x a).obj (w.recipe.total z x' a').obj :=
  act (w.recipe.total z x a).β (w.recipe.total z x' a').β f

def transfer (z : Z) (x : Qty) (b : ℚ) (x' : Qty) (b' : ℚ) {a a'}
    (f : Mor (meal U p a) (meal U p a')) :
    Mor (w.earns z x b a) (w.earns z x' b' a') :=
  Pocket.takeMap w.credit.isSome _ _ (w.acts z x x' f)

def insert (z : Z) (x : Qty) (b : ℚ) (a) :
    Mor (w.earns z x b a) (w.recipe.total z x a).obj :=
  (w.pocket z x b a).insert

lemma insert_monic (z : Z) (x : Qty) (b : ℚ) (a) :
    (w.insert z x b a).Monic := Pocket.take_monic _ _

variable {w} {x x' x'' : Qty} {b b' b'' : ℚ} {a a' a'' : Batch M.N}


variable {f : Mor (meal U p a) (meal U p a')} {g : Mor (meal U p a') (meal U p a'')}

lemma Paid.accord {t : Tape M a a'} (h : w.Paid x b x' b' t) (h₀ : w.Full x a)
    (h₁ : w.Full x' a') : w.Accord x b x' b' (mealMap U p t) :=
  ⟨h₀, h₁, h.sends, h.carries⟩

lemma Accord.paid {t : Tape M a a'} (h : w.Accord x b x' b' (mealMap U p t)) :
    w.Paid x b x' b' t := ⟨h.sends,h.carries⟩

lemma Accord.id (h : w.Full x a) (b : ℚ) :
    w.Accord x b x b (aid (meal U p a)) :=
  ⟨h,h,by simp,by simp⟩

lemma Accord.seq (h : w.Accord x b x' b' f) (h' : w.Accord x' b' x'' b'' g) :
    w.Accord x b x'' b'' (f ≫ₐ g) := by
  refine ⟨h.src,h'.tgt,fun i => ?_, ?_⟩ <;> rw [Mor.seq_push]
  · exact (g.push_mono (h.sends i)).trans (h'.sends i)
  · exact (g.push_mono h.carries).trans h'.carries

section
variable [U.CI]

scoped instance completeStep {h : I → Heart} : LengthComplete (Heart.step U h).C :=
  inferInstanceAs (LengthComplete (Heart.plan U h).cat)



variable (z : Z)

lemma share_eq :
    w.share z x b a = spread (w.recipe.total z x a).β (w.cut x b a) := by
  let h := isLUB_iSup (f := fun i => ((w.recipe.total z x a).β i).push (w.cut x b a))
  exact (Classical.epsilon_spec ⟨_, h⟩).unique h

lemma Full.insert_range (h : w.Full x a) (b) :
    (w.insert z x b a).range = w.share z x b a := by
  refine Pocket.take_range _ _ ?_
  intro unpaid
  have e : w.credit = none := by simpa using unpaid
  have eq : w.cut x b a = ⊤ := by rw [cut, e]; rfl
  obtain ⟨_, u⟩ := h
  rw [share_eq, eq, (u _).spread_top]

lemma Accord.comm (h : w.Accord x b x' b' f) (i) :
    (w.recipe.total z x a).β i ≫ₐ w.acts z x x' f =
    f ≫ₐ (w.recipe.total z x' a').β i :=
  (h.src.choose_spec z).comm (h.tgt.choose_spec z) h.sends i

lemma Accord.push (h : w.Accord x b x' b' f) :
    (w.acts z x x' f).push (w.share z x b a) =
    spread (w.recipe.total z x' a').β (f.push (w.cut x b a)) := by
  rw [share_eq, spread_natural (h.comm z)]

lemma Accord.share (h : w.Accord x b x' b' f) :
    (w.acts z x x' f).push (w.share z x b a) ≤ w.share z x' b' a' := by
  rw [h.push, share_eq]
  exact mono_spread h.carries


lemma Accord.insert (h : w.Accord x b x' b' f) :
    w.transfer z x b x' b' f ≫ₐ w.insert z x' b' a' =
    w.insert z x b a ≫ₐ w.acts z x x' f :=
  Pocket.takeMap_insert _ (h.share z)

lemma Accord.transfer_seq (h : w.Accord x b x' b' f)
    (h' : w.Accord x' b' x'' b'' g) :
    w.transfer z x b x'' b'' (f ≫ₐ g) =
      w.transfer z x b x' b' f ≫ₐ w.transfer z x' b' x'' b'' g := by
  apply (w.insert_monic z _ _ _).cancel.mp
  rw [(h.seq h').insert, Mor.seq_assoc, h'.insert,
    ← Mor.seq_assoc, h.insert, Mor.seq_assoc]
  unfold acts
  rw [(h.src.choose_spec z).act_seq (h.tgt.choose_spec z)
    (h'.tgt.choose_spec z) h.sends h'.sends]

lemma Full.transfer_id (h : w.Full x a) (b) :
    w.transfer z x b x b (aid (meal U p a)) = aid _ := by
  apply (w.insert_monic z _ _ _).cancel.mp
  rw [(Accord.id h b).insert, acts, (h.choose_spec z).act_id, Mor.seq_aid, Mor.aid_seq]

lemma Accord.epic (h : w.Accord x b x' b' f) (he : f.push (w.cut x b a) = w.cut x' b' a') :
    (w.transfer z x b x' b' f).Epic := by
  rw [Mor.epic_iff_range]
  apply (w.insert_monic z _ _ _).push_injective
  rw [Mor.push_top, h.tgt.insert_range, ← Mor.range_seq, h.insert,
    Mor.range_seq, h.src.insert_range, h.push, he, share_eq]


lemma Full.earned_length (h : w.Full x a) (b) :
    len _ (w.earns z x b a) = rk (w.share z x b a) := by
  rw [← h.insert_range]
  exact ((len _).rk_monic (w.insert_monic z x b a)).symm

lemma Accord.transfer_zero (h : w.Accord x b x' b' f) (e : f = 0) :
    w.transfer z x b x' b' f = 0 := by
  have q : w.acts z x x' f = 0 := by
    apply (h.src.choose_spec z).ext
    intro i; rw [h.comm]; simp [e]
  apply (w.insert_monic z _ _ _).cancel.mp
  rw [h.insert, q, Mor.seq_zero, Mor.zero_seq]

lemma Accord.transfer_add {f' : Mor (meal U p a) (meal U p a')}
    (h : w.Accord x b x' b' f) (h' : w.Accord x b x' b' f')
    (hh : w.Accord x b x' b' (f + f')) :
    w.transfer z x b x' b' (f + f') =
      w.transfer z x b x' b' f + w.transfer z x b x' b' f' := by
  have q : w.acts z x x' (f + f') = w.acts z x x' f + w.acts z x x' f' := by
    apply (h.src.choose_spec z).ext
    intro i; rw [hh.comm, Mor.seq_add, h.comm, h'.comm, Mor.add_seq]
  apply (w.insert_monic z _ _ _).cancel.mp
  rw [hh.insert, Mor.add_seq, h.insert, h'.insert, q, Mor.seq_add]


end

/-- Isomorphic earnings situation. -/
structure Match (w : Wage U p Z) (x : Qty) (b : ℚ) (x' : Qty) (b' : ℚ) {a a'}
    (f : Mor (meal U p a) (meal U p a')) : Prop where
  src : w.Full x a
  tgt : w.Full x' a'
  iso : f.IsIso
  k : ∀ z, f.push (w.recipe.k x a z) = w.recipe.k x' a' z
  cut : f.push (w.cut x b a) = w.cut x' b' a'

lemma Match.accord (h : w.Match x b x' b' f) : w.Accord x b x' b' f :=
  ⟨h.src,h.tgt, fun i => (h.k i).le,h.cut.le⟩

lemma Match.inv (h : w.Match x b x' b' f) :
    w.Match x' b' x b h.iso.iso.inv := by
  have inv : f ≫ₐ h.iso.iso.inv = aid _ := h.iso.iso.hom_inv
  refine ⟨h.tgt,h.src,h.iso.iso.inv_isIso, fun i => ?_, ?_⟩
  · rw [← h.k, ← Mor.seq_push, inv]; simp
  · rw [← h.cut, ← Mor.seq_push, inv]; simp

lemma Match.transfer_iso [U.CI] (h : w.Match x b x' b' f) (z) :
    (w.transfer z x b x' b' f).IsIso := by
  refine ⟨w.transfer z _ _ _ _ h.iso.iso.inv, ?_, ?_⟩
  · rw [← h.accord.transfer_seq _ h.inv.accord]
    exact (congrArg _ h.iso.iso.hom_inv).trans (h.src.transfer_id _ _)
  · rw [← h.inv.accord.transfer_seq _ h.accord]
    exact (congrArg _ h.iso.iso.inv_hom).trans (h.tgt.transfer_id _ _)

lemma Match.accord_square {a₂} {x₂ : Qty} {b₂}
    {f' : Mor (meal U p a'') (meal U p a₂)}
    {i : Mor (meal U p a) (meal U p a'')}
    {j : Mor (meal U p a') (meal U p a₂)}
    (hi : w.Match x b x'' b'' i)
    (hj : w.Match x' b' x₂ b₂ j)
    (h : w.Accord x b x' b' f)
    (sq : f ≫ₐ j = i ≫ₐ f') :
    w.Accord x'' b'' x₂ b₂ f' := by
  rw [(hi.iso.iso.hom_seq_eq_iff).mp sq.symm]
  exact hi.inv.accord.seq (h.seq hj.accord)

end Wage
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
