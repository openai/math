module

public import OAI.NumberTheory.Langlands.Law.Shift
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.CategoryTheory.Langlands.TensorScaling

/-!
# Endomorphism reduction, shifts on coefficients
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands

open scoped Ac

variable {A B C : Ac.{0}} {n : ℕ}

private theorem augment {x : C} {a : A} (t : Test C A)
    {i : Mor t.left.src x} {j : Mor t.left.tgt x}
    {u : Mor t.right.src a} {v : Mor t.right.tgt a}
    {s k z w} (hi : i ≫ₐ s = aid _) (hj : j ≫ₐ k = aid _)
    (hu : u ≫ₐ z = aid _) (hv : v ≫ₐ w = aid _)
    (S : BiAF C A B) {r : ∀ {x y : B}, Mor x y → ℝ} (hr : RespectsSplit r) :
    r (t.pair S) =
      r ((Test.mk t.n ⟨_,_,fun m => s ≫ₐ t.left.arr m ≫ₐ j⟩
                         ⟨_,_,fun m => z ≫ₐ t.right.arr m ≫ₐ v⟩).pair S) := by
  simp only [Test.pair,Fmt.pair,S.map_seq,← Mor.seq_sum,← Mor.sum_seq]
  have p : S.map i u ≫ₐ S.map s z = aid _ := by rw [← S.map_seq,hi,hu,S.map_aid]
  have q : S.map j v ≫ₐ S.map k w = aid _ := by rw [← S.map_seq,hj,hv,S.map_aid]
  rw [hr.pre p,hr.post q]

variable [Tensor A] [Tensor B] [Abel A] [Measured A] [Abel B] [Measured B]
  (F : AF C B) (j : TFun A B)

variable {S : ActionA C A}

theorem end_balanced [TensorMeasured A]
    (h : ∀ {x : C} {H : A}, 0 < len A H → ∀ {n : ℕ}
      (p : Fin n → Mor x x) (q : Fin n → Mor H H),
      let t : Test C A := ⟨n,⟨_,_,p⟩,⟨_,_,q⟩⟩
      observe F j.toAF t = (len B).rk (F.map (t.pair S))) :
    IsBalanced S (observe F j.toAF) := by
  intro t
  let a := bip t.right.src (bip t.right.tgt (tUnit A))
  let x := bip t.left.src t.left.tgt
  have hi : (bip.inl : Mor _ x) ≫ₐ bip.fst = aid _ := bip.inl_fst ..
  have hj : (bip.inr : Mor _ x) ≫ₐ bip.snd = aid _ := bip.inr_snd ..
  have hu : (bip.inl : Mor _ a) ≫ₐ bip.fst = aid _ := bip.inl_fst ..
  have hv : (bip.inl ≫ₐ bip.inr : Mor _ a) ≫ₐ bip.snd ≫ₐ bip.fst = aid _ := by simp
  rw [observe_rk]
  refine (augment t hi hj hu hv ((tensorBi B).pre F j.toAF) (len B).respectsSplit).trans
    (Eq.trans (h ?_ _ _) (augment t hi hj hu hv S ((len B).respectsSplit.map F)).symm)
  rw [Length.bip,Length.bip,len_tUnit]
  exact add_pos_of_nonneg_of_pos ((len A).nonneg _)
    (add_pos_of_nonneg_of_pos ((len A).nonneg _) zero_lt_one)


/-- Amplifying all coefficients internally. -/
theorem amp_internal (shift : InvariantShift S (observe F j.toAF))
    (t : Test C A) {a : A} (ha : 0 < len A a) :
    (len B).rk (F.map ((t.map (.id _) (tRight a)).pair S)) =
      len A a * (len B).rk (F.map (t.pair S)) := by
  let e : BiAI (S.post (S.right a)) (S.pre (.id _) (tRight a)) :=
    ⟨fun x z => S.assoc x z a,fun f g => S.assoc_nat f g (aid _)⟩
  have eq := ((len B).respectsSplit.map F).sq _ _ (Fmt.pair_biAI e t.left t.right)
  refine eq.symm.trans ?_
  rw [← Fmt.map_pair, ← observe_rk F j, ← TLaw.pull_rk, shift a ha]
  exact congrArg (_ * ·) (observe_rk F j (t.pair S))


/-- Amplifying all coefficients externally. -/
theorem amp_external [TensorMeasured B] (hj : j.toAF.Scales 1)
    (t : Test C A) (a : A) :
    observe F j.toAF (t.map (.id _) (tRight a)) =
      len A a * observe F j.toAF t := by
  let Z := (tensorBi B).pre F j.toAF
  let e : BiAI (Z.post (tRight (j a))) (Z.pre (.id _) (tRight a)) :=
    ⟨fun x b => (tAssoc ..).trans ((tensorBi B).iso (.refl _) (j.mul b a)), by
      intro x y b c f g
      change (F.map f ⊗ₐ j.map g) ▷ₐ j a ≫ₐ (tAssoc ..).hom ≫ₐ
        (aid _ ⊗ₐ (j.mul c a).hom) =
        ((tAssoc ..).hom ≫ₐ (aid _ ⊗ₐ (j.mul b a).hom)) ≫ₐ
          F.map f ⊗ₐ j.map (g ▷ₐ a)
      rw [← Mor.seq_assoc,tAssoc_nat,Mor.seq_assoc,Mor.seq_assoc,
        ← tMap_seq, ← tMap_seq,Mor.seq_aid,Mor.aid_seq]
      rw [← j.mul_nat,j.map_aid]⟩
  change observeBi (Z.pre (.id _) (tRight a)) t = _
  rw [← observeBi_iso e, observeBi_post _ (tRight_scales _),hj.len_eq]
  rfl

end OAI.NumberTheory.Langlands.Law

