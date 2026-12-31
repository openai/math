module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Data
public import OAI.NumberTheory.Langlands.FPi

/-!
# Products of marked lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

variable {I : Type} {ι B : I → Type} [∀ i, AddCommGroup (B i)]

/-- Combined coordinates: axes indexed by sigma type. -/
def combine :
    ((i : I) → G (ι i) (B i)) ≃+ G (Sigma ι) ((i : I) → B i) where
  toFun x := (fun ij => (x ij.1).1 ij.2, fun i => (x i).2)
  invFun y i := (fun j => y.1 ⟨i,j⟩, y.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] lemma combine_fst (x : (i : I) → G (ι i) (B i)) (ij : Sigma ι) :
    (combine x).1 ij = (x ij.1).1 ij.2 := rfl

@[simp] lemma combine_snd (x : (i : I) → G (ι i) (B i)) (i : I) :
    (combine x).2 i = (x i).2 := rfl

@[simp] lemma combine_symm_fst (x : G (Sigma ι) ((i : I) → B i)) (i : I) (j : ι i) :
    (combine.symm x i).1 j = x.1 ⟨i,j⟩ := rfl

@[simp] lemma combine_symm_snd (x : G (Sigma ι) ((i : I) → B i)) (i : I) :
    (combine.symm x i).2 = x.2 i := rfl

/-- External product lattice on combined coordinates. -/
def ML.pi (J : (i : I) → ML (ι i) (B i)) : ML (Sigma ι) ((i : I) → B i) where
  carrier := {x | ∀ i, combine.symm x i ∈ J i}
  zero_mem' i := (J i).zero_mem
  add_mem' hx hy i := (J i).add_mem (hx i) (hy i)
  neg_mem' hx i := (J i).neg_mem (hx i)

@[simp] lemma ML.mem_pi {J : (i : I) → ML (ι i) (B i)}
    {x : G (Sigma ι) ((i : I) → B i)} :
    x ∈ ML.pi J ↔ ∀ i, combine.symm x i ∈ J i := Iff.rfl

/-- Product lattice identification. -/
def ML.combineEquiv (J : (i : I) → ML (ι i) (B i)) :
    ((i : I) → J i) ≃+ ML.pi J where
  toFun x := ⟨combine fun i => (x i).val, fun i => (x i).property⟩
  invFun x i := ⟨combine.symm x.val i, x.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] lemma ML.combineEquiv_val (J : (i : I) → ML (ι i) (B i)) (x : ∀ i, J i) :
    (ML.combineEquiv J x).val = combine fun i => (x i).val := rfl

@[simp] lemma ML.combineEquiv_symm_val (J : (i : I) → ML (ι i) (B i))
    (x : ML.pi J) (i : I) :
    ((ML.combineEquiv J).symm x i).val = combine.symm x.val i := rfl

variable [Finite I] {D : I → ALab finiteKit}

/-- Product marking. -/
def Mark.pi (J : (i : I) → Mark (ι i) (B i) (D i)) :
    Mark (Sigma ι) ((i : I) → B i) (ALab.fpi D) where
  J := ML.pi fun i => (J i).J
  digit := {
    toFun x i := (J i).digit ((ML.combineEquiv fun i => (J i).J).symm x i)
    map_zero' := funext fun i => map_zero (J i).digit
    map_add' _ _ := by
      funext i
      rw [map_add, Pi.add_apply, map_add]
      rfl
  }

lemma Mark.pi_J (J : (i : I) → Mark (ι i) (B i) (D i)) :
    (Mark.pi J).J = ML.pi fun i => (J i).J := rfl

lemma Mark.pi_digit (J : (i : I) → Mark (ι i) (B i) (D i)) (x : (Mark.pi J).J) (i : I) :
    (Mark.pi J).digit x i =
    (J i).digit ((ML.combineEquiv fun i => (J i).J).symm x i) := rfl

variable {M : I → Lab finiteKit}

/-- Product message, unsmoothed. -/
def Msg.pi (m : (i : I) → Msg (ι i) (B i) (M i)) :
    Msg (Sigma ι) ((i : I) → B i) (Lab.fpi M) where
  σ ij := (m ij.1).σ ij.2
  smooth := none
  m v := combine fun i => (m i).m (v i)

@[simp] lemma Msg.pi_σ (m : (i : I) → Msg (ι i) (B i) (M i)) (ij : Sigma ι) :
    (Msg.pi m).σ ij = (m ij.1).σ ij.2 := rfl

@[simp] lemma Msg.pi_smooth (m : (i : I) → Msg (ι i) (B i) (M i)) :
    (Msg.pi m).smooth = none := rfl

@[simp] lemma Msg.pi_m (m : (i : I) → Msg (ι i) (B i) (M i)) (v : Lab.fpi M) :
    (Msg.pi m).m v = combine fun i => (m i).m (v i) := rfl

lemma Msg.Valid.pi {m : (i : I) → Msg (ι i) (B i) (M i)} (h : ∀ i, (m i).Valid) :
    (Msg.pi m).Valid where
  pos ij := (h ij.1).pos ij.2
  fair := by simp

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
