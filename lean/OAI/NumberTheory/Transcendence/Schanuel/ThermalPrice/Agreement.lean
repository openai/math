module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Averaging
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Selection
public import OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Inequality

/-!
# Label approximation from the modular flow inequality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

open PeriodRelations.ModularFlow PeriodRelations.TensorCost

namespace Agreement
open Tile Robust

variable (K)

def ink (T : Tile) (x : T.X) : K := if T.word x then 1 else 0

lemma ink_sturdy (T : Tile) : NonzeroIntegral (ink K T) := by
  refine ⟨fun h => ?_,fun _ => ?_⟩
  · simpa [ink,T.word_iff] using congrFun h 0
  · unfold ink; split
    · exact isIntegral_one
    · exact isIntegral_zero

lemma offer (relay : MixedTate.Obstruction.Relay.Principle) (hv : v.Tight) (ht : 0 < t)
    (T : Tile) (bit : Binary T.layout) (one : Fintype.card T.Params = 2)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (z : I → Plane),
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (L : Layout Plane A) (y : A → K),
      NonzeroIntegral y ∧ ∀ σ (P : LocalPrice v (some σ) t),
        P.log L y - frost v L y ≤
        ∑ i, (P.log (T.layout.map (z i + ·)) (ink K T) - (T.w + t/2)*Real.log 2 + ε) := by
  let δ := ε / ((1+t) * Real.log 2)
  have hd : 0 < δ := by unfold δ; positivity
  have de : ε = δ * ((1+t) * Real.log 2) := (div_mul_cancel₀ _ (by positivity)).symm
  obtain ⟨r,m,hr,hm,cash⟩ := T.cash relay hd
  rw [← T.size] at cash
  let : NeZero r := ⟨by omega⟩
  let : NeZero m := ⟨by omega⟩
  let I := T.Slots r m
  let z : I → Plane := fun i => loc T.site i.2
  let H := many T.encode.range I
  let N i := T.layout.map (z i + ·)
  let n : ℝ := Fintype.card I
  let x := tpi (fun _ : I => ink K T)
  have cx : K.subtype ∘ x = tpi (fun _ => T.Y) := by ext; simp [x,tpi,ink,Y,apply_ite]
  have receipt : PriceGain v t (Layout.pi N) x (n*(T.w-δ) - (δ*n - n/2)*t) := by
    refine payout hv (sturdy_prod (fun _ => ink_sturdy K T)) H ?_
      (Binary.array (fun _ => bit.map _)) ?_ (T.box r m) (T.free r m)
      ?_ ?_ ?_ cash
    · have h : Fintype.card T.encode.range = Fintype.card T.Params :=
        Fintype.card_congr (Equiv.ofInjective _ T.encode_inj).symm
      rw [many_card]
      convert! (congrArg (fun a : ℕ => ((a ^ Fintype.card I : ℕ) : ℝ)) (h.trans one)) using 1
      · congr!
      simp [n]
    · rw [cx]
      ext a
      simp [Y,tpi,word_iff,Finset.prod_boole,ind,H,many]
    · intro; unfold box gate; split <;> simp
    · intro a a' b ha ha' d
      exact T.test_sep r m ((T.box_nonzero r m (a,b)).mp ha)
        ((T.box_nonzero r m (a',b)).mp ha') (fun i => (T.word_iff _).mpr (d i))
    · rw [cx]
      exact T.box_send r m
  obtain ⟨A,fa,na,L,y,hy,h⟩ := receipt
  refine ⟨I,inferInstance,inferInstance,z,A,fa,na,L,y,hy,fun σ P =>
    (h σ P).trans (le_of_eq ?_)⟩
  rw [P.log_prod N (fun _ => (ink_sturdy K T).ne),
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n,N]
  rw [de]
  ring

open scoped RealInnerProductSpace
variable (hs : s.Nonempty)

abbrev enum (s : Finset Plane) := (Fintype.equivFin s).symm

def stripe (hs : s.Nonempty) : Block where
  k := 1
  m := Fintype.card s
  M := Matrix.of fun _ _ => 1
  rank := by
    obtain ⟨a,ha⟩ := hs
    exact linearIndependent_unique_iff.mpr (fun h => by
      simpa using congrFun h ((enum s).symm ⟨a,ha⟩))
  minors _ _ := Or.inl (by rw [Matrix.det_fin_one]; rfl)
  site i := enum s i
  tie := Equiv.refl _
  D := ZMod 2

def slip (hs : s.Nonempty) : Tile where
  n := 1
  block _ := stripe hs

lemma bit : Binary (slip hs).layout where
  translate := (slip hs).shift.translate
  double x := funext fun i =>
    (show ∀ a : ZMod 2, a+a = 0 by decide) (x i)

lemma one : Fintype.card (slip hs).Params = 2 := by
  unfold Params
  rw [Fintype.card_pi]
  simp_rw [Fintype.card_fun]
  change ∏ _ : Fin 1, Fintype.card (ZMod 2) ^ Fintype.card (Fin 1) = 2
  simp [ZMod.card]

lemma wins {g : Plane} (i) (hi : (slip hs).pivot g i) :
    ⟪(slip hs).site i,g⟫ = Cap.support s g := by
  refine le_antisymm (Cap.le_support (enum s i.2).property _) ?_
  rw [Cap.support,dite_eq_left hs]
  refine Finset.sup'_le _ _ fun x hx => ?_
  obtain ⟨j,e⟩ := (enum s).surjective ⟨x,hx⟩
  rw [← show (enum s j).val = x from congrArg Subtype.val e]
  by_contra! lt
  exact hi (Submodule.subset_span ⟨j,Or.inl lt,rfl⟩)

lemma value : (slip hs).w = width s := by
  have size : bits (slip hs).Params = 1 := by rw [bits, Nat.card_eq_fintype_card, one]; norm_num
  have calcW g : (slip hs).weight g = Cap.support s g := by
    rw [← one_mul (Cap.support s g), ← size, ← (slip hs).pivot_bits g, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · rw [wins hs i ‹_›]
    · simp
  simp_rw [Tile.w, calcW, width_integral]

def pack : (s → ZMod 2) ≃ (slip hs).X where
  toFun f i := f (enum s i.2)
  invFun g p := g ⟨(0:Fin 1), (enum s).symm p⟩
  left_inv f := by simp
  right_inv g := by
    funext ⟨b,i⟩
    have e : b = (0:Fin 1) := @Subsingleton.elim (Fin 1) _ _ _
    subst b
    exact congrArg (fun j => g ⟨(0:Fin 1),j⟩) ((enum s).symm_apply_apply i)

lemma valid (f : s → ZMod 2) :
    (slip hs).word (pack hs f) ↔ ∀ a b, f a = f b := by
  change (∀ _ : Fin 1, ∃ p : Fin 1 → ZMod 2, ∀ i,
    f (enum s i) = ∑ r, (1:ℤ) • p r) ↔ _
  simp only [one_smul,Fin.sum_univ_one]
  constructor
  · intro h a b
    obtain ⟨p,hp⟩ := h 0
    obtain ⟨i,rfl⟩ := (enum s).surjective a
    obtain ⟨j,rfl⟩ := (enum s).surjective b
    exact (hp i).trans (hp j).symm
  · intro h _
    obtain ⟨a,ha⟩ := hs
    exact ⟨fun _ => f ⟨a,ha⟩, fun _ => h _ _⟩

lemma planeTensor_agree :
    planeTensor (die s) (face K s) = planeTensor (slip hs).layout (ink K (slip hs)) := by
  refine planeTensor_equiv (pack hs) (fun _ _ _ h i => h (enum s i.2)) ?_
  intro f
  simp only [face,shared,ink,valid]
  split_ifs <;> rfl

lemma read_agree (P : LocalPrice v c t) z :
    P.log ((die s).map (z + ·)) (face K s) =
      P.log ((slip hs).layout.map (z + ·)) (ink K (slip hs)) := by
  rw [LocalPrice.log,LocalPrice.log,LocalPrice.ρ,LocalPrice.ρ,planeTensor_map,planeTensor_map,planeTensor_agree K hs]

theorem exists_labels (relay : MixedTate.Obstruction.Relay.Principle) (hv : v.Tight) (ht : 0 < t) :
    LabelApprox K v t := by
  intro s hs ε he
  obtain ⟨I,fi,ni,z,A,fa,na,L,y,hy,h⟩ :=
    offer K relay hv ht (slip hs) (bit hs) (one hs) he
  refine ⟨I,fi,ni,z,A,fa,na,L,y,hy,fun σ P => ?_⟩
  simp_rw [read_agree K hs P,par, ← value hs]
  exact h σ P

end Agreement
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
