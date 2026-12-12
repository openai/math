module

public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.FiniteTensor

/-!
# Splitting by grading

This asymmetric construction is an ℓ² contraction retracting the tensor map.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Circuit.BundleLabels CAT StateSpace Filter
open scoped Topology unitInterval

variable {ι κ α β : Type} {p q r n : ℕ}

variable [Facts]

namespace StateSpace
variable {A : StateSpace}

def busQ (x : A (ComplexDigits n (ι ⊕ κ))) : A (ComplexDigits n ι) :=
  gradeQuotient (ComplexDigits.binary ..).toEquiv x

def busK (x : A (ComplexDigits n (ι ⊕ κ))) : A (ComplexDigits n κ) :=
  gradeKernel (ComplexDigits.binary ..).toEquiv x

@[simp] lemma busQ_tensor (x : A (ComplexDigits n ι)) (y : A (ComplexDigits n κ)) :
    busQ (busTensor x y) = x := gradeQuotient_pack ..

@[simp] lemma busK_tensor (x : A (ComplexDigits n ι)) (y : A (ComplexDigits n κ)) :
    busK (busTensor x y) = y := gradeKernel_pack ..

lemma dist_busQ (x y : A (ComplexDigits n (ι ⊕ κ))) :
    dist (busQ x) (busQ y) ≤ dist x y := dist_gradeQuotient ..

lemma dist_busK (x y : A (ComplexDigits n (ι ⊕ κ))) :
    dist (busK x) (busK y) ≤ dist x y := dist_gradeKernel ..

end StateSpace

namespace Microstates
variable (d : Microstates)

lemma busQ_splice (h : n = p + q)
    (x : d.A (ComplexDigits p (ι ⊕ κ))) (y : d.A (ComplexDigits q (ι ⊕ κ))) :
    busQ (d.splice h x y) = d.splice h (busQ x) (busQ y) := by
  rw [busQ, splice,
    gradeQuotient_run (zipChart (ComplexDigits.binary ..).toEquiv (ComplexDigits.binary ..).toEquiv)
      _ _ (ComplexDigits.chart p q h ι).symm (ComplexDigits.chart p q h κ).symm (fun _ _ => rfl),
    gradeQuotient_zip]
  rfl

lemma busK_splice (h : n = p + q)
    (x : d.A (ComplexDigits p (ι ⊕ κ))) (y : d.A (ComplexDigits q (ι ⊕ κ))) :
    busK (d.splice h x y) = d.splice h (busK x) (busK y) := by
  rw [busK, splice,
    gradeKernel_run (zipChart (ComplexDigits.binary ..).toEquiv (ComplexDigits.binary ..).toEquiv)
      _ _ (ComplexDigits.chart p q h ι).symm (ComplexDigits.chart p q h κ).symm (fun _ _ => rfl),
    gradeKernel_zip]
  rfl

variable [Finite ι] [Finite κ]

lemma busQ_step : busQ (d.step (ι ⊕ κ) n) = d.step ι n := by
  rw [← busTensor_step, busQ_tensor]

lemma busK_step : busK (d.step (ι ⊕ κ) n) = d.step κ n := by
  rw [← busTensor_step, busK_tensor]

lemma grow_busQ (x : d.A (Board r (ι ⊕ κ))) (n) :
    d.grow (busQ x) n = busQ (d.grow x n) := by
  unfold grow extendDigits
  split
  · rw [busQ_splice, busQ_splice]
    simp [busQ, cold, hot, gradeQuotient_anchor]
  · rw [busQ_step]

lemma grow_busK (x : d.A (Board r (ι ⊕ κ))) (n) :
    d.grow (busK x) n = busK (d.grow x n) := by
  unfold grow extendDigits
  split
  · rw [busK_splice, busK_splice]
    simp [busK, cold, hot, gradeKernel_anchor]
  · rw [busK_step]

omit [Facts] in
private lemma compPair {a b c : ℝ} (hc : 0 ≤ c) (h : a^2 + b^2 ≤ c^2) :
    a ≤ c ∧ b ≤ c :=
  ⟨le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg b)).trans h) hc,
   le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg a)).trans h) hc⟩

lemma lowTest_splitGrade (x : d.A (Board n (ι ⊕ κ))) (t) :
    d.lowTest t (busQ x) ≤ d.lowTest t x ∧ d.lowTest t (busK x) ≤ d.lowTest t x := by
  apply compPair (lowTest_nonneg ..)
  have l := displacement_unzip (ComplexDigits.binary _ ι κ).toEquiv (ComplexDigits.binary _ ι κ)
    (tiny n t _) (tiny n t _) (tiny n t _) (fun _ => rfl) (d.cold _) x
  rw [cold, gradeQuotient_anchor, gradeKernel_anchor] at l
  exact l

lemma highTest_splitGrade (x : d.A (Board n (ι ⊕ κ))) (t) :
    d.highTest t (busQ x) ≤ d.highTest t x ∧ d.highTest t (busK x) ≤ d.highTest t x := by
  apply compPair (highTest_nonneg ..)
  have l := displacement_unzip (ComplexDigits.binary _ ι κ).toEquiv (ComplexDigits.binary _ ι κ)
    (coarse n t _) (coarse n t _) (coarse n t _) (fun _ => rfl) x (d.hot _)
  rw [hot, gradeQuotient_anchor, gradeKernel_anchor] at l
  exact l

variable {d} {f : d.Series (ι ⊕ κ)}

lemma Tight.leftGrade (hf : d.Tight f) : d.Tight (fun n => busQ (f n)) where
  low h := squeeze_zero (fun _ => lowTest_nonneg ..) (fun _ => (lowTest_splitGrade ..).1) (hf.low h)
  high h := squeeze_zero (fun _ => highTest_nonneg ..) (fun _ => (highTest_splitGrade ..).1) (hf.high h)

lemma Fine.leftGrade (hf : d.Fine f) : d.Fine (fun n => busQ (f n)) where
  tight := hf.tight.leftGrade
  caps := hf.caps.mono (fun _ h => h.gradeQuotient (.of_addEquiv (ComplexDigits.binary ..)))
  near := by
    obtain ⟨a,h⟩ := hf.near
    refine ⟨a,h.mono (fun n l => ?_)⟩
    exact (congrArg (dist (busQ (f n))) (d.busQ_step (ι:=ι) (κ:=κ)).symm).trans_le
      ((dist_busQ ..).trans l)

lemma Tight.rightGrade (hf : d.Tight f) : d.Tight (fun n => busK (f n)) where
  low h := squeeze_zero (fun _ => lowTest_nonneg ..) (fun _ => (lowTest_splitGrade ..).2) (hf.low h)
  high h := squeeze_zero (fun _ => highTest_nonneg ..) (fun _ => (highTest_splitGrade ..).2) (hf.high h)

lemma Fine.rightGrade (hf : d.Fine f) : d.Fine (fun n => busK (f n)) where
  tight := hf.tight.rightGrade
  caps := hf.caps.mono (fun _ h => h.gradeKernel (.of_addEquiv (ComplexDigits.binary ..)))
  near := by
    obtain ⟨a,h⟩ := hf.near
    refine ⟨a,h.mono (fun n l => ?_)⟩
    exact (congrArg (dist (busK (f n))) (d.busK_step (ι:=ι) (κ:=κ)).symm).trans_le
      ((dist_busK ..).trans l)

variable (d) in
/-- Split by grading. -/
def splitGrade (x : d.Pad (ι ⊕ κ)) : d.Pad ι × d.Pad κ :=
  (x.fine.leftGrade.pad, x.fine.rightGrade.pad)

variable {x : d.Pad (ι ⊕ κ)}

lemma Realizes.leftGrade (hx : Realizes f x) :
    Realizes (fun n => busQ (f n)) (d.splitGrade x).1 :=
  x.fine.leftGrade.realizes.congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => dist_busQ ..) ((x.realizes.eq_iff hx).mp rfl))

lemma Realizes.rightGrade (hx : Realizes f x) :
    Realizes (fun n => busK (f n)) (d.splitGrade x).2 :=
  x.fine.rightGrade.realizes.congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => dist_busK ..) ((x.realizes.eq_iff hx).mp rfl))

lemma Realizes.splitGrade_eq {y : d.Pad ι} {z : d.Pad κ} {g : d.Series ι} {h : d.Series κ}
    (hx : Realizes f x) (hy : Realizes g y) (hz : Realizes h z)
    (hq : ∀ n, busQ (f n) = g n) (hk : ∀ n, busK (f n) = h n) :
    d.splitGrade x = (y,z) :=
  Prod.ext
    (hx.leftGrade.unique (hy.congr (.of_forall (fun n => (hq n).symm))))
    (hx.rightGrade.unique (hz.congr (.of_forall (fun n => (hk n).symm))))

variable (d)

@[simp] lemma splitGrade_tensor (x : d.Pad ι) (y : d.Pad κ) :
    d.splitGrade (d.tensor x y) = (x,y) :=
  (x.realizes.tensor y.realizes).splitGrade_eq x.realizes y.realizes
    (fun _ => busQ_tensor ..) (fun _ => busK_tensor ..)

lemma sq_splitGrade (x y : d.Pad (ι ⊕ κ)) :
    dist (d.splitGrade x).1 (d.splitGrade y).1 ^ 2 + dist (d.splitGrade x).2 (d.splitGrade y).2 ^ 2 ≤ dist x y ^ 2 :=
  le_of_tendsto_of_tendsto'
    (((x.realizes.leftGrade.dist y.realizes.leftGrade).pow 2).add
      ((x.realizes.rightGrade.dist y.realizes.rightGrade).pow 2))
    ((x.realizes.dist y.realizes).pow 2)
    (fun _ => dist_grade ..)

lemma dist_leftGrade (x y : d.Pad (ι ⊕ κ)) :
    dist (d.splitGrade x).1 (d.splitGrade y).1 ≤ dist x y :=
  (compPair dist_nonneg (d.sq_splitGrade x y)).1

lemma dist_rightGrade (x y : d.Pad (ι ⊕ κ)) :
    dist (d.splitGrade x).2 (d.splitGrade y).2 ≤ dist x y :=
  (compPair dist_nonneg (d.sq_splitGrade x y)).2

lemma sq_embed_splitGrade (x : d.A (Board n (ι ⊕ κ))) (y : d.Pad (ι ⊕ κ)) :
    dist (d.embed (busQ x)) (d.splitGrade y).1.val ^ 2 +
    dist (d.embed (busK x)) (d.splitGrade y).2.val ^ 2 ≤
    dist (d.embed x) y.val ^ 2 :=
  le_of_tendsto_of_tendsto'
    ((((d.lim_embed _).dist y.realizes.leftGrade).pow 2).add
      (((d.lim_embed _).dist y.realizes.rightGrade).pow 2))
    (((d.lim_embed x).dist y.realizes).pow 2)
    (fun _ => by rw [grow_busQ, grow_busK]; exact dist_grade ..)

lemma dist_embed_leftGrade (x : d.A (Board n (ι ⊕ κ))) (y : d.Pad (ι ⊕ κ)) :
    dist (d.embed (busQ x)) (d.splitGrade y).1.val ≤ dist (d.embed x) y.val :=
  (compPair dist_nonneg (d.sq_embed_splitGrade x y)).1

lemma dist_embed_rightGrade (x : d.A (Board n (ι ⊕ κ))) (y : d.Pad (ι ⊕ κ)) :
    dist (d.embed (busK x)) (d.splitGrade y).2.val ≤ dist (d.embed x) y.val :=
  (compPair dist_nonneg (d.sq_embed_splitGrade x y)).2

variable [Finite α] [Finite β]

lemma splitGrade_reindex (e : ι ≃ α) (h : κ ≃ β) (x : d.Pad (ι ⊕ κ)) :
    d.splitGrade (d.reindex (e.sumCongr h) x) =
      (d.reindex e (d.splitGrade x).1, d.reindex h (d.splitGrade x).2) :=
  (x.realizes.reindex _).splitGrade_eq (x.realizes.leftGrade.reindex _) (x.realizes.rightGrade.reindex _)
    (fun _ => gradeQuotient_run _ _ _ _ (ComplexDigits.reindex _ h).toEquiv (by intros; rfl) _)
    (fun _ => gradeKernel_run _ _ _ (ComplexDigits.reindex _ e).toEquiv _ (by intros; rfl) _)

lemma splitGrade_zip (x : d.Pad (ι ⊕ κ)) (y : d.Pad (α ⊕ β)) :
    d.splitGrade (d.reindex (Equiv.sumSumSumComm ..) (d.tensor x y)) =
      (d.tensor (d.splitGrade x).1 (d.splitGrade y).1, d.tensor (d.splitGrade x).2 (d.splitGrade y).2) := by
  refine ((x.realizes.tensor y.realizes).reindex _).splitGrade_eq
    (x.realizes.leftGrade.tensor y.realizes.leftGrade)
    (x.realizes.rightGrade.tensor y.realizes.rightGrade) ?_ ?_
  · intro n
    rw [busQ, busReindex, busTensor, ← run_seq,
      gradeQuotient_run (zipChart (ComplexDigits.binary ..).toEquiv (ComplexDigits.binary ..).toEquiv)
        _ _ (ComplexDigits.binary _ ι α).toEquiv.symm (ComplexDigits.binary _ κ β).toEquiv.symm,
      gradeQuotient_zip]
    · rfl
    · intro q k; exact Prod.ext (funext fun | .inl _ => rfl | .inr _ => rfl)
        (funext fun | .inl _ => rfl | .inr _ => rfl)
  · intro n
    rw [busK, busReindex, busTensor, ← run_seq,
      gradeKernel_run (zipChart (ComplexDigits.binary ..).toEquiv (ComplexDigits.binary ..).toEquiv)
        _ _ (ComplexDigits.binary _ ι α).toEquiv.symm (ComplexDigits.binary _ κ β).toEquiv.symm,
      gradeKernel_zip]
    · rfl
    · intro q k; exact Prod.ext (funext fun | .inl _ => rfl | .inr _ => rfl)
        (funext fun | .inl _ => rfl | .inr _ => rfl)

/-- Swap just the left summands between two copies. -/
def swapLeft (ι κ : Type) : Equiv.Perm ((ι ⊕ κ) ⊕ (ι ⊕ κ)) :=
  ((Equiv.sumComm ι κ).sumCongr (.refl _)).trans <|
  (Equiv.sumSumSumComm ..).trans <|
  ((Equiv.sumComm κ ι).sumCongr (.refl _))

lemma split_of_swapLeft (x : d.Pad (ι ⊕ κ))
    (h : d.reindex (swapLeft ι κ) (d.tensor x x) = d.tensor x x) :
    x = d.tensor (d.splitGrade x).1 (d.splitGrade x).2 := by
  let y := d.reindex (Equiv.sumComm ..) x
  have hy : d.reindex (Equiv.sumSumSumComm ..) (d.tensor y x) = d.tensor y x := by
    rw [swapLeft, reindex_trans, reindex_trans, reindex_tensor, reindex_refl] at h
    apply (d.isometry_reindex ((Equiv.sumComm κ ι).sumCongr (.refl _))).injective
    rw [h, reindex_tensor, reindex_refl]
    exact congrArg (fun z => d.tensor z x) (d.reindex_symm (Equiv.sumComm ..) x).symm
  have hz := d.splitGrade_zip y x
  rw [hy, splitGrade_tensor] at hz
  obtain ⟨a,b,hx⟩ : ∃ a b, x = d.tensor a b := ⟨_,_,congrArg Prod.snd hz⟩
  rw [hx, splitGrade_tensor]

lemma splitGrade_tensorFamily {J : Type} [fi : Finite J]
    {S T : J → Type} [∀ j, Finite (S j)] [∀ j, Finite (T j)]
    (x : ∀ j, d.Pad (S j ⊕ T j)) :
    d.splitGrade (d.reindex (Equiv.sigmaSumDistrib S T) (d.tensorFamily x)) =
      (d.tensorFamily (fun j => (d.splitGrade (x j)).1), d.tensorFamily (fun j => (d.splitGrade (x j)).2)) := by
  induction J, fi using nary_induction_fin with
  | empty => exact Subsingleton.elim ..
  | peel J j ih =>
    let y := d.reindex (Equiv.sigmaSumDistrib ..)
      (d.tensorFamily (fun k : {k // k ≠ j} => x k))
    have h : d.reindex (Equiv.sigmaSumDistrib S T) (d.tensorFamily x) =
        d.reindex ((unpeel j S).sumCongr (unpeel j T))
          (d.reindex (Equiv.sumSumSumComm ..) (d.tensor (x j) y)) := by
      let := Fintype.ofFinite J
      rw [tensorFamily_splitAt _ x j]
      apply d.address_injective
      simp only [y, address_reindex, address_tensor, address_tensorFamily]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine congrArg (fun s => d.address s _) ?_
        funext a; cases a <;> rfl
      · refine Finset.prod_congr rfl fun k _ => ?_
        refine congrArg (fun s => d.address s _) ?_
        funext a; cases a <;> rfl
    rw [h, splitGrade_reindex, splitGrade_zip, ih]
    exact congrArg₂ Prod.mk
      (d.tensorFamily_splitAt (fun j => (d.splitGrade (x j)).1) j).symm
      (d.tensorFamily_splitAt (fun j => (d.splitGrade (x j)).2) j).symm

lemma splitGrade_tensorRows (x : α → d.Pad (ι ⊕ κ)) :
    d.splitGrade (d.reindex (Equiv.prodSumDistrib ..) (d.tensorRows x)) =
      (d.tensorRows (fun i => (d.splitGrade (x i)).1), d.tensorRows (fun i => (d.splitGrade (x i)).2)) := by
  have e : (Equiv.sigmaEquivProd α (ι ⊕ κ)).trans (Equiv.prodSumDistrib ..) =
      (Equiv.sigmaSumDistrib ..).trans
        ((Equiv.sigmaEquivProd α ι).sumCongr (Equiv.sigmaEquivProd α κ)) :=
    Equiv.ext fun | ⟨_,.inl _⟩ => rfl | ⟨_,.inr _⟩ => rfl
  rw [tensorRows, ← reindex_trans, e, reindex_trans, splitGrade_reindex, splitGrade_tensorFamily]
  rfl

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel
