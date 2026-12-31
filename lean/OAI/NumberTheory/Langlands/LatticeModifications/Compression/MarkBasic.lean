module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.MLBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Pi

/-!
# Operations on marked lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

variable {ι ι' B B' : Type} [AddCommGroup B] [AddCommGroup B']
  {M : Lab finiteKit} {D : ALab finiteKit}

namespace Mark

variable {J K : Mark ι B D}

lemma ext (h : J.J = K.J)
    (he : ∀ (x : G ι B) (hx : x ∈ J.J) (hx' : x ∈ K.J),
      J.digit ⟨x, hx⟩ = K.digit ⟨x, hx'⟩) : J = K := by
  cases J; cases K
  cases h
  congr
  ext
  apply he

lemma mk_mem_J0 {x} (hx : x ∈ J.J) :
    x ∈ J.J0 ↔ J.digit ⟨x,hx⟩ = 0 := by
  constructor
  · rintro ⟨_, h, rfl⟩
    exact h
  · exact fun h => ⟨⟨x,hx⟩,h,rfl⟩

lemma J0_le (J : Mark ι B D) : J.J0 ≤ J.J := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

lemma mem_J0 {x} :
    x ∈ J.J0 ↔ ∃ hx : x ∈ J.J, J.digit ⟨x,hx⟩ = 0 :=
  ⟨fun h => ⟨J.J0_le h, (mk_mem_J0 _).mp h⟩, fun ⟨_,h⟩ => (mk_mem_J0 _).mpr h⟩

lemma Valid.relIndex_J0 (h : J.Valid) :
    J.J0.relIndex J.J = Nat.card D := by
  have : J.J0.addSubgroupOf J.J = J.digit.ker :=
    AddSubgroup.ext fun x => mk_mem_J0 x.property
  rw [AddSubgroup.relIndex, this]
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective J.digit h.surj).toEquiv

lemma Valid.lattice0 (h : J.Valid) : IsML J.J0 :=
  have := h.lattice
  IsML.of_relIndex J.J0_le (by rw [h.relIndex_J0]; exact Nat.card_pos.ne')

lemma Valid.vol_J0 [Fintype ι] (h : J.Valid) :
    J.J0.vol = Nat.card D * J.J.vol := by
  have := h.lattice
  have := h.lattice0
  rw [IsML.vol_of_le J.J0_le, h.relIndex_J0]

section Push

variable (L : V ι ≃ₗ[ℝ] V ι') (e : B ≃+ B')

lemma Valid.push [Fintype ι] [Fintype ι'] (h : J.Valid) :
    (J.push L e).Valid where
  lattice := have := h.lattice; inferInstanceAs (IsML (J.J.push L e))
  surj := h.surj.comp (J.J.moveEquiv L e).symm.surjective

@[simp] lemma push_refl (J : Mark ι B D) :
    J.push (.refl _ _) (.refl _) = J :=
  ext (ML.push_refl _) fun _ _ _ => rfl

lemma push_J : (J.push L e).J = J.J.push L e := rfl

lemma push_J0 : (J.push L e).J0 = J.J0.push L e := by
  ext
  rw [ML.mem_push, mem_J0, mem_J0]
  constructor <;> rintro ⟨h, hd⟩
  · exact ⟨(ML.mem_push ..).mp h, hd⟩
  · exact ⟨(ML.mem_push ..).mpr h, hd⟩

lemma push_trans (J : Mark ι B D) {ι'' B'' : Type} [AddCommGroup B'']
    (L' : V ι' ≃ₗ[ℝ] V ι'') (e' : B' ≃+ B'') :
    J.push (L.trans L') (e.trans e') = (J.push L e).push L' e' :=
  ext (ML.push_trans ..) fun _ _ _ => rfl

end Push
end Mark

lemma Msg.Valid.push {m : Msg ι B M} (h : m.Valid)
    (L : V ι ≃ₗ[ℝ] V ι) (e : B ≃+ B') : (m.push L e).Valid :=
  ⟨h.pos,h.fair⟩

section Pi

variable {I : Type} {ι B : I → Type} [∀ i, AddCommGroup (B i)]

/-- Repackage vectors in sigma axes. -/
def uncurryV : (∀ i, V (ι i)) ≃ₗ[ℝ] V (Sigma ι) where
  toFun x ij := x ij.1 ij.2
  invFun x i j := x ⟨i,j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Block diagonal. -/
def block (L : ∀ i, V (ι i) ≃ₗ[ℝ] V (ι i)) :
    V (Sigma ι) ≃ₗ[ℝ] V (Sigma ι) :=
  (uncurryV.symm.trans (LinearEquiv.piCongrRight L)).trans uncurryV

lemma block_apply (L : ∀ i, V (ι i) ≃ₗ[ℝ] V (ι i))
    (x : V (Sigma ι)) (ij : Sigma ι) :
    block L x ij = L ij.1 (fun j => x ⟨ij.1,j⟩) ij.2 := rfl

lemma ML.pi_mem_proj {J : ∀ i, ML (ι i) (B i)} {x : V (Sigma ι)} :
    x ∈ (ML.pi J).proj ↔ ∀ i, uncurryV.symm x i ∈ (J i).proj := by
  simp_rw [ML.mem_proj]
  rw [Classical.skolem]
  rfl

lemma ML.IsBasis.pi {J : ∀ i, ML (ι i) (B i)} {L : ∀ i, V (ι i) ≃ₗ[ℝ] V (ι i)}
    (h : ∀ i, (J i).IsBasis (L i)) : (ML.pi J).IsBasis (block L) := by
  intro x
  rw [ML.pi_mem_proj, Sigma.forall]
  exact forall_congr' fun i => h i (uncurryV.symm x i)

instance IsML.pi [Fintype I] [∀ i, Fintype (ι i)]
    (J : ∀ i, ML (ι i) (B i)) [∀ i, IsML (J i)] :
    IsML (ML.pi J) := by
  choose L h using fun i => IsML.exists_basis (J i)
  apply (ML.IsBasis.pi h).isML
  intro x hx y hy he
  apply combine.symm.injective
  funext i
  exact IsML.fst_inj (hx i) (hy i) (congrArg (fun z => uncurryV.symm z i) he)

variable {D : I → ALab finiteKit}

lemma Mark.Valid.pi [Fintype I] [∀ i, Fintype (ι i)]
    {J : ∀ i, Mark (ι i) (B i) (D i)} (h : ∀ i, (J i).Valid) :
    (Mark.pi J).Valid where
  lattice := by
    have := fun i => (h i).lattice
    exact IsML.pi _
  surj x := by
    choose y hy using fun i => (h i).surj (x i)
    exact ⟨ML.combineEquiv _ y, funext hy⟩

lemma Mark.pi_J0 [Finite I] (J : ∀ i, Mark (ι i) (B i) (D i)) :
    (Mark.pi J).J0 = ML.pi fun i => (J i).J0 := by
  ext
  rw [mem_J0, ML.mem_pi]
  simp_rw [mem_J0]
  constructor
  · rintro ⟨h, hd⟩ i
    exact ⟨h i, congrFun hd i⟩
  · intro h
    exact ⟨fun i => (h i).choose, funext fun i => (h i).choose_spec⟩

lemma Mark.push_block [Finite I] (J : ∀ i, Mark (ι i) (B i) (D i))
    (L : ∀ i, V (ι i) ≃ₗ[ℝ] V (ι i)) :
    (Mark.pi J).push (block L) (.refl _) =
     Mark.pi fun i => (J i).push (L i) (.refl _) := by
  refine Mark.ext ?_ fun _ _ _ => rfl
  ext
  simp only [push_J, pi_J, ML.mem_push, ML.mem_pi]
  rfl

end Pi
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
