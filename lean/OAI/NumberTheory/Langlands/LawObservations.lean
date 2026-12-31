module

public import OAI.NumberTheory.Langlands.Law.Split
public import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # Computing observations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands

open scoped Ac

variable {A B C D : Ac.{0}} [Abel B] [Measured B]

omit [Measured B] in
theorem _root_.OAI.NumberTheory.Langlands.Length.respectsSplit (ℓ : Length B ℝ) : RespectsSplit ℓ.rk where
  pre {Z X Y p i} h f := by
    refine le_antisymm (ℓ.rk_seq_le_right ..) ?_
    simpa only [← Mor.seq_assoc, h, Mor.aid_seq] using ℓ.rk_seq_le_right i (p ≫ₐ f)
  post {X Y Z i p} h f := by
    refine le_antisymm (ℓ.rk_seq_le_left ..) ?_
    simpa only [Mor.seq_assoc, h, Mor.seq_aid] using ℓ.rk_seq_le_left (f ≫ₐ i) p

theorem observeBi_iso {H K : BiAF C A B} (e : BiAI H K) :
    observeBi H = observeBi K :=
  funext fun t => (len B).respectsSplit.sq _ _ (Fmt.pair_biAI e t.left t.right)

theorem observeBi_post [Abel D] [Measured D] (H : BiAF C A B)
    {F : AF B D} {r} (h : F.Scales r) (t : Test C A) :
    observeBi (H.post F) t = r * observeBi H t := by
  rw [observeBi, Test.pair, ← Fmt.map_pair, h.rk_mul]; rfl

variable [Tensor B]

theorem observe_iso {F G : AF C B} {i j : AF A B} (e : AI F G) (d : AI i j) :
    observe F i = observe G j :=
  funext fun t => (len B).respectsSplit.sq _ _
    (Fmt.pair_iso (tensorBi B) (.ofAI t.left e) (.ofAI t.right d))

theorem observe_post [Abel D] [Measured D] [Tensor D]
    (F : AF C B) (i : AF A B)
    {j : TFun B D} (h : j.toAF.Scales 1) :
    observe (F.seq j.toAF) (i.seq j.toAF) = observe F i := by
  let H := (tensorBi B).pre F i
  let e : BiAI ((tensorBi D).pre (F.seq j.toAF) (i.seq j.toAF)) (H.post j) :=
    ⟨fun X a => j.mul (F X) (i a), fun f g => j.mul_nat (F.map f) (i.map g)⟩
  refine (observeBi_iso e).trans (funext fun t => ?_)
  rw [observeBi_post H h, one_mul]; rfl

theorem observe_single (F : AF C B) (j : AF A B)
    {X Y : C} {a b : A} (f : Mor X Y) (g : Mor a b) :
    observe F j (.one f g) = (len B).rk (F.map f ⊗ₐ j.map g) := by
  rw [observe, observeBi, Test.pair_one]
  rfl

theorem own_rk (F : AF C B) {X Y : C} (f : Mor X Y) :
    (own F).rk f = (len B).rk (F.map f) := by
  rw [own, TLaw.rk, observe_single]
  exact (len B).respectsSplit.sq _ _ (tRUnit_nat _)

theorem own_mass (F : AF C B) (X : C) : (own F).mass X = len B (F X) := by
  rw [TLaw.mass, own_rk, F.map_aid, Length.rk_aid]

variable [Tensor A]

theorem observe_rk (F : AF C B) (j : TFun A B) {X Y : C} (f : Mor X Y) :
    (observe F j.toAF).rk f = (len B).rk (F.map f) := by
  rw [TLaw.rk, observe_single, j.map_aid, ← own_rk, own, TLaw.rk, observe_single]
  let e V := (tensorBi B).iso (IsoA.refl V) j.unit.symm
  refine (len B).respectsSplit.sq (e _) (e _) ?_
  change _ ≫ₐ (aid _ ⊗ₐ j.unit.inv) =
    (aid _ ⊗ₐ j.unit.inv) ≫ₐ (_ ⊗ₐ aid _)
  simp [← tMap_seq]

theorem observe_mass (F : AF C B) (j : TFun A B) (X : C) :
    (observe F j.toAF).mass X = len B (F X) := by
  rw [TLaw.mass, observe_rk, F.map_aid, Length.rk_aid]

end OAI.NumberTheory.Langlands.Law

