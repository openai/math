module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block.Variance
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Work
public import OAI.NumberTheory.Langlands.SpectatorLift

/-!
# Packing independent slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block

open CategoryTheory.Langlands

open scoped Ac
open Backstage
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    {W : Backstage C M} {f : TFun C D}

@[instance_reducible]
def chip (f : TFun C D) {Y : C} (A : W.Lift Y) : Block W f Unit :=
  ⟨.single f Y, fun _ => A⟩

variable {I : Type} [Finite I] {Y : I → C}

/-- Pure product without passive factor. -/
@[instance_reducible]
def pack (f : TFun C D) (A : ∀ i, W.Lift (Y i)) : Block W f I :=
  ⟨.single f (tAll Y), cellLift A⟩

variable [Abel C] [Abel M]

@[instance_reducible]
def pack_split (f : TFun C D) (hw : W.Good)
    (A : ∀ i, W.Lift (Y i)) {J K : Type} [Finite J] [Finite K] (e : J ⊕ K ≃ I) :
    (pack f A).Wire
      ((pack f (fun j => A (e (.inl j)))).tensor (pack f (fun k => A (e (.inr k))))) e.symm :=
  ⟨.ofRaw _ _ (tAllSplit Y e), by
    intro i
    obtain ⟨s,rfl⟩ := e.surjective i
    rw [e.symm_apply_apply]
    cases s with
    | inl j => exact has_split_inl A hw e j
    | inr k => exact has_split_inr A hw e k⟩

variable [Abel D] [Measured D]

lemma pack_fair (r : Studio f W)
    {A : ∀ i, W.Lift (Y i)} {d : I → M → ℝ} {R} (hp : 0 ≤ R)
    (h : ∀ i, (chip f (A i)).Fair (fun _ => d i) R) :
    (pack f A).Fair d R := by
  refine ⟨r,hp,fun i => ?_⟩
  have k := ((h i).paid ()).pad (.single _ (tRest Y i))
  exact ⟨k.toPermit,k.bounds⟩

lemma pack_works {J L : Type} [Fintype J] {B : Book M J L} {q : Params}
    (r : Regime W f B q)
    {A : ∀ i, W.Lift (Y i)} (h : ∀ i, (chip f (A i)).Works B q) :
    (pack f A).Works B q :=
  ⟨r, pack_fair r.toStudio r.valid.R_pos.le (fun i => (h i).rest),
    fun s _ hx => pack_fair r.toStudio r.valid.R_pos.le
      (fun i => (h i).spin (fun _ => s i) hx)⟩

variable [LengthComplete D] {R : ℝ}

lemma steady_empty {I : Type} [Fintype I] [IsEmpty I]
    {X : Block W f I} {d : I → M → ℝ} (h : X.Fair d R) :
    X.Steady d R 0 0 := by
  refine ⟨h,le_rfl,fun Z => ?_⟩
  have e : (X.pad Z).fees d R = fun _ => 0 := by ext; simp [fees]
  rw [e]
  refine ⟨by simp,fun F _ => ?_⟩
  simp [earn,gross,collect,center,-Score.nd2_zero_sq]
  positivity

private lemma pack_one {Y : Unit → C} {A : ∀ i, W.Lift (Y i)} {d μ v}
    (h : (chip f (A ())).Steady d R μ v) :
    (pack f A).Steady d R μ v := by
  let e : (pack f A).Wire
      ((chip f (A ())).pad (.single f (tRest Y ()))) (.refl Unit) :=
    ⟨.ofRaw _ _ (tLast Y ()), fun _ => has_last A ()⟩
  exact (h.pad _).move e.symm (fun _ => rfl)

lemma pack_steady [TensorExact C] [TensorMeasured D]
    (r : Studio f W) (hp : 0 ≤ R)
    {I : Type} [Fintype I] {Y : I → C}
    {A : ∀ i, W.Lift (Y i)} {d : I → M → ℝ} {μ v : I → ℝ}
    (h : ∀ i, (chip f (A i)).Steady (fun _ => d i) R (μ i) (v i)) :
    (pack f A).Steady d R (∑ i, μ i) (∑ i, v i) := by
  induction hn : Fintype.card I generalizing I with
  | zero =>
    have : IsEmpty I := Fintype.card_eq_zero_iff.mp hn
    simpa using steady_empty (pack_fair r hp (fun i => (h i).toFair))
  | succ n ih =>
    let e : Fin n ⊕ Unit ≃ I := Fintype.equivOfCardEq (by simp [hn])
    let u := fun i => e (.inl i)
    let w := fun i => e (.inr i)
    have a : (pack f (fun i => A (u i))).Steady (d ∘ u) R
        (∑ i, μ (u i)) (∑ i, v (u i)) :=
      ih (fun i => h (u i)) (Fintype.card_fin _)
    have b : (pack f (fun i => A (w i))).Steady (d ∘ w) R (μ (w ())) (v (w ())) :=
      pack_one (h (w ()))
    have sums (g : I → ℝ) : ∑ i, g i = (∑ i, g (u i)) + g (w ()) := by
      rw [← e.sum_comp g, Fintype.sum_sum_type]
      simp [u,w]
    rw [sums μ,sums v]
    exact (a.tensor b).move (pack_split f r.good A e).symm (by rintro (i|i) <;> rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block
