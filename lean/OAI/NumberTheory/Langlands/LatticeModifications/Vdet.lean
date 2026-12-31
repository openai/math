module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wallet
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Field

/-!
# Wallet index zero

The index computes valuation of the determinant. This valuation
is zero even without using neutrality: summands balance themselves.
The computation works also after an arbitrary change of desk frame.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Matrix

variable {ι B E R : Type} [DecidableEq ι] [Fintype ι] [CommRing R] {n : ℕ}

lemma Shelf.fill_det [Fintype B] [Fintype E] (s : Shelf ι n E B)
    (x : B → Gauge n E R) : GeneralLinearGroup.det (s.fill x) =
      ∏ b, ∏ e, GeneralLinearGroup.det (x b e) := by
  classical
  let σ : (Fin n × B × E) ⊕ {i // i ∉ Set.range s.col} ≃ ι :=
    (Equiv.sumCongr (((Equiv.prodComm ..).trans (Equiv.prodAssoc ..)).trans
      (Equiv.ofInjective s.col s.col.injective)) (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range s.col))
  have h : (s.fill x).val.submatrix σ σ =
      fromBlocks (blockDiagonal fun i => (x i.1 i.2).val) 0 0 1 := by
    refine Matrix.ext ?_
    rintro (⟨i, b, e⟩|i) (⟨j, c, d⟩|j)
    · rw [fromBlocks_apply₁₁, blockDiagonal_apply]
      change (s.fill x).val (s.strip b e i) (s.strip c d j) =
        if (b, e) = (c, d) then _ else _
      split
      · next h => cases h; exact s.fill_diag ..
      · next h =>
        apply s.fill_other
        rintro ⟨k, hk⟩
        have := s.col.injective hk
        cases this
        exact h rfl
    · refine s.fill_other (j := j.1) x ?_ i
      rintro ⟨_, h⟩
      exact j.2 ⟨_, h⟩
    · refine s.fill_other' (i := i.1) x ?_ j
      rintro ⟨_, h⟩
      exact i.2 ⟨_, h⟩
    · rw [fromBlocks_apply₂₂, one_apply]
      exact (s.fill_row x i.2 j.1).trans (by simp only [Subtype.val_inj])
  apply Units.ext
  change _ = Units.coeHom R _
  simp_rw [map_prod]
  change (s.fill x).val.det = _
  rw [← det_submatrix_equiv_self σ, h, det_fromBlocks_zero₂₁,
    det_one, mul_one, det_blockDiagonal, Fintype.prod_prod_type]
  rfl

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {s : BankSpec}

lemma Shelf.fill_det_shift [Fintype s.Lane] [Fintype s.Wire] (r : s.shelf ι)
    {S : Type} [CommRing S] (f : R →+* S) (τ : Equiv.Perm s.Wire) (x : s.Bank R) :
    GeneralLinearGroup.det (r.fill (s.shift τ f x)) =
      Units.map f.toMonoidHom (GeneralLinearGroup.det (r.fill x)) := by
  rw [r.fill_det, r.fill_det]
  simp_rw [map_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  conv_rhs => rw [← τ.symm.prod_comp]
  exact Finset.prod_congr rfl fun _ _ => GeneralLinearGroup.map_det ..

namespace Profile

variable [Fintype E]

lemma fill_det_fromZero (P : Profile n E)
    (b : Option P.Aux) (r : (P.spec b).shelf ι) (x : Gauge n E R) :
    GeneralLinearGroup.det (r.fill (P.fromZero b x)) = 1 := by
  cases b with
  | some i =>
    change GeneralLinearGroup.det (r.fill 1) = _
    rw [map_one, map_one]
  | none =>
    rw [r.fill_det]
    refine (Fintype.prod_bool (fun b => ∏ e, GeneralLinearGroup.det (P.fromZero none x b e))).trans ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun e _ => ?_
    have h : GeneralLinearGroup.det (MGL.contragredient (x e)) =
        GeneralLinearGroup.det ((x e)⁻¹) :=
      Units.ext (det_transpose _)
    change GeneralLinearGroup.det (MGL.contragredient (x e)) * GeneralLinearGroup.det (x e) = _
    rw [h, map_inv, inv_mul_cancel]

end Profile

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]

lemma Shelf.fill_det_ord_turn [Fintype s.Lane] [Fintype s.Wire]
    (r : s.shelf ι) (σ : Equiv.Perm s.Wire) (U y : s.Bank (Laurent p K))
    (h : GeneralLinearGroup.det (r.fill U) = 1) (D : ℕ) :
    (GeneralLinearGroup.det (r.fill (s.turn σ D U y))).val.ord = 0 := by
  let d := GeneralLinearGroup.det.comp (r.fill (R := Laurent p K))
  have e (x) : (d (s.spool σ 1 x)).val.ord = (d x).val.ord := by
    rw [BankSpec.spool, show d _ = _ from r.fill_det_shift ..]
    exact Laurent.ord_map (RingHom.injective _) _
  have d1 : (d (s.turn σ 1 U y)).val.ord = 0 := by
    rw [s.turn_one, map_mul, map_mul, show d U = 1 from h, one_mul,
      Units.val_mul, Laurent.ord_mul, e, ← Laurent.ord_mul, ← Units.val_mul,
      ← map_mul, inv_mul_cancel, map_one]
    exact Laurent.ord_one
  change (d _).val.ord = _
  induction D with
  | zero => rw [s.turn_zero, map_one]; exact Laurent.ord_one
  | succ D ih => rw [s.turn_succ, map_mul, Units.val_mul, Laurent.ord_mul, e, d1, ih, add_zero]

open Hasse

variable {D c m : ℕ} {sig : Sig c m}

lemma Shelf.index (r : s.shelf (Fin m)) (Z : s.Bank (Laurent p K))
    (h : (r.pair D Z).HasSig sig) :
    (GeneralLinearGroup.det (r.fill Z)).val.ord = ↑sig.index := by
  rw [h.index, Pair.N, Pair.back, Lat.mass_gauge, Lat.mass_map]
  simp only [sub_add_eq_sub_sub_swap, sub_self, zero_sub]
  exact Lat.mass_rat _

lemma Profile.index_transcript [Fintype E] (P : Profile n E)
    {σ : Equiv.Perm E} {b} {d : P.Desk b} {v : P.VertexData (Laurent p K)}
    {u : (P.spec b).Bank (Laurent p K)}
    {r : (P.spec b).shelf (Fin m)}
    (h : (r.pair D (P.transcript σ D v d u)).HasSig sig) :
    sig.index = 0 :=
  WithTop.coe_eq_zero.mp ((r.index _ h).symm.trans
    (r.fill_det_ord_turn _ _ _ (P.fill_det_fromZero b r _) D))

lemma Profile.index_script [Fintype E] (P : Profile n E)
    {σ : Equiv.Perm E} {b} {d : P.Desk b} {v : P.VertexData (Laurent p K)}
    {r : (P.spec b).shelf (Fin m)}
    (h : (r.pair D (P.script σ D v d)).HasSig sig) :
    sig.index = 0 := by
  rw [← P.transcript_one] at h
  exact P.index_transcript h

namespace Wall.Shape

variable {R' : Roster} (S : Shape R')
variable {i : R'.I} {b : Option (S.profile i).Aux} {d : (S.profile i).Desk b}
variable {r : ((S.profile i).spec b).shelf (Fin m)}

lemma index_wallet {A : R'.Alg} [PerfectRing A R'.p]
    (ha : IsField A) {x : S.atlas ⊤ A} (h : (S.wallet i D d r x).HasSig sig) :
    sig.index = 0 := by
  let := ha.toField
  exact (S.profile i).index_script h

end Wall.Shape
end OAI.NumberTheory.Langlands.LatticeModifications
