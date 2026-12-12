module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Dec
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Weight indexing on a simple complex

For an increasing-filtration diagram, we check (membership in)

    simple(Dec W) = Dec(W convoluted with stupid filtration of simple).

Also the representative criterion on cohomology.
-/

@[expose] public section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence.Deligne.WDiag

open Cx Cell ZArrow

variable {J : Type*} [Category* J] (X : WDiag Jᵒᵖ) (A : Cell J)
variable {n : ℤ}

/-- The condition on a cochain in the convolution filtration of a simple:
at vertex of degree d, the component (supported in internal degree n-d)
is in W of level m+d. -/
def Convolution (m : ℤ) (x : (A.coh X.tot).E n) : Prop :=
  ∀ i q, x.val i q ∈ (X.obj (op (A.X i))).S (m + A.deg i) q

lemma convolution_absolute (w : ℤ) (x : (A.coh X.tot).E n) :
    X.Convolution A (w-n) x ↔
      ∀ i q, x.val i q ∈ (X.obj (op (A.X i))).S (w-q) q := by
  refine forall_congr' fun i => forall_congr' fun q => ?_
  by_cases h : A.deg i + q = n
  · rw [show w-n + A.deg i = w-q by omega]
  rw [x.supp i q h]
  exact iff_of_true (AddSubgroup.zero_mem _) (AddSubgroup.zero_mem _)

/-- The décalage condition. -/
lemma coh_dec (w : ℤ) (x : (A.coh X.tot).E n) :
    x ∈ Set.range ((A.cohNat (X.dec.inc w)).f n) ↔
      X.Convolution A (w-n) x ∧ X.Convolution A (w-(n+1)) ((A.coh X.tot).d rfl x) := by
  rw [convolution_absolute, convolution_absolute]
  have aux {k} (y : (A.coh (X.dec.W w)).E k) (i q) :
      ((A.cohNat (X.dec.inc w)).f k y).val i q ∈ (X.obj (op (A.X i))).S (w-q) q := by
    rw [val_cohNat]
    exact ((X.mem_dec _ _ _).mp ⟨_, rfl⟩).1
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨aux y, by rw [(A.cohNat _).comm]; exact aux _⟩
  rintro ⟨hx,hd⟩
  rw [A.range_cohNat]
  intro i
  rw [X.mem_dec]
  let q := n - A.deg i
  refine ⟨hx i q, ?_⟩
  let G := (X.obj (op (A.X i))).S (w-(q+1)) (q+1)
  have step : ∑ j, (act X.tot (A.d i j)).f (q+1) (x.val j (q+1)) ∈ G := by
    apply G.sum_mem
    intro j _
    obtain ⟨y,e⟩ := hx j (q+1)
    rw [← e]
    exact ⟨_, (act_nat_apply (X.inc _) (A.d i j) y).symm⟩
  specialize hd i (q+1)
  rw [val_d' _ _ _ rfl] at hd
  have h := G.zsmul_mem (G.sub_mem hd step) (Cx.sign (A.deg i))
  rw [add_sub_cancel_left, ← mul_smul, sign_mul_self, one_smul] at h
  exact h

lemma coh_dec_H (w : ℤ) (x : (A.coh X.tot).H n) :
    x ∈ Set.range ((A.cohNat (X.dec.inc w)).H n) ↔
      ∃ t, (A.coh X.tot).Cycle t ∧ (A.coh X.tot).cl t = x ∧ X.Convolution A (w-n) t := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨t,ht,rfl⟩ := (A.coh _).cl_surj y
    exact ⟨_, ht.map _, ((A.cohNat _).H_cl ht).symm,
      ((X.coh_dec ..).mp ⟨_, rfl⟩).1⟩
  rintro ⟨t,ht,rfl,c⟩
  obtain ⟨s,rfl⟩ := (X.coh_dec A w t).mpr
    ⟨c, by rw [ht]; exact fun _ _ => AddSubgroup.zero_mem _⟩
  rw [Cx.Cycle, (A.cohNat _).comm] at ht
  exact ⟨_, (A.cohNat _).H_cl
    ((A.inj_cohNat _ (fun _ => X.dec.inj w _ _))
      (ht.trans (map_zero _).symm))⟩

end OAI.NumberTheory.Transcendence.Deligne.WDiag
