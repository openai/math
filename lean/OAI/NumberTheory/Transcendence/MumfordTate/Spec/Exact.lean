module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Transport
public import OAI.NumberTheory.Transcendence.Deep.Et.CellCont
public import OAI.NumberTheory.Transcendence.Deep.Et.FiniteCell
import OAI.NumberTheory.Transcendence.Modularity.LLC.TContinuous
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Galois

public section

open AlgebraicGeometry CategoryTheory Filter Topology Module Matrix Function

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Cell Deep Groups Arith.Local

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {A : Cell (SchFT K)} {B : Cell (SchFT L)}
    {f : B.Along A (Sp.map (algebraMap K L))} (hf : f.IsCart)


lemma galois_sq (σ : Gal(L/K)) :
    Sp.map σ.toRingHom ≫ Sp.map (algebraMap K L) = Sp.map (algebraMap K L) := by
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext σ.commutes)

lemma galois_mul (σ τ : Gal(L/K)) :
    galoisAlong hf (σ * τ) = (galoisAlong hf σ).comp' (galoisAlong hf τ)
      (Sp.map (σ * τ).toRingHom)
      (Sp.map_comp _ _).symm :=
  (hf.act_comp' (galois_sq σ) (galois_sq τ) _).symm

variable (i : ℤ)

section
variable [EtCellContinuous.{0}] [IsAlgClosure K L]

set_option maxHeartbeats 900000 in
lemma galois_lc (R : Type) [Ring R] (x : B.Het R i) :
    IsLocallyConstant (fun σ => (galoisAlong hf σ).pullHet R i x) := by
  obtain ⟨t, ht⟩ := hf.finite_act_pullHet x
  intro s
  apply isOpen_iff_mem_nhds.mpr
  intro σ hσ
  have k : ∀ᶠ τ in 𝓝 σ, ∀ a : t, τ a = σ a := eventually_all.mpr fun _ =>
    continuous_krull_iff.mp continuous_id' _ (Algebra.IsAlgebraic.isAlgebraic _) σ
  filter_upwards [k] with τ hτ
  have e : (galoisAlong hf (σ⁻¹ * τ)).pullHet R i x = x := ht _ (galois_sq _) (fun a ha =>
    σ.symm_apply_eq.mpr (hτ ⟨a, ha⟩))
  let δ := σ⁻¹ * τ
  have hmul : σ * δ = τ := mul_inv_cancel_left σ τ
  have hcomp := congrArg
    (fun g : B.Along B (Sp.map (σ * δ).toRingHom) => g.pullHet R i x)
    (galois_mul hf σ δ)
  have hmap := DFunLike.congr_fun
    (Along.pullHet_comp' R i (galoisAlong hf σ) (galoisAlong hf δ)
      (w := Sp.map (σ * δ).toRingHom) (Sp.map_comp _ _).symm) x
  have hchange := hcomp.trans (hmap.trans (congrArg ((galoisAlong hf σ).pullHet R i) e))
  have hmem : ((galoisAlong hf (σ * δ)).pullHet R i) x ∈ s :=
    (congrArg (· ∈ s) hchange).mpr hσ
  exact hmul ▸ hmem


variable [EtFinite] [CharZero L] (p : ℕ) [Fact p.Prime]

lemma continuous_galois (x : B.ET p i) (l : B.ET p i →ₗ[ℚ_[p]] ℚ_[p]) :
    Continuous (fun σ => l ((galoisAlong hf σ).pullET p i x)) := by
  let T := B.etTower p i
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have : ∀ n, Finite (T n) := B.finite_etTower p i
  have h : T.Strict := B.strict_etTowerX (SFT.forget _) p i
  induction x using TensorProduct.inductionOn with
  | add _ _ a b =>
    simp_rw [map_add]
    exact a.add b
  | tmul r x =>
    have e : r • T.toRat x = TensorProduct.tmul ℤ_[p] r x := by
      change r • TensorProduct.tmul ℤ_[p] (1 : ℚ_[p]) x = _
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [← e]
    have eq (σ) : (galoisAlong hf σ).pullET p i (T.toRat x) =
        T.toRat ((galoisAlong hf σ).pullETZ p i x) := ATower.Hom.rat_toRat _ _
    simp_rw [map_smul, eq]
    refine (continuous_const (y := r)).smul (h.continuous (l.restrictScalars ℤ_[p] ∘ₗ T.toRat)
      (fun σ => (galoisAlong hf σ).pullETZ p i x) (fun n => ?_))
    exact galois_lc hf i _ (x n)


end

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

variable [ArtinKit] {s : K →+* ℂ} {t : L →+* ℂ}
variable {i} {n : Type} [DecidableEq n] [Fintype n] (r : A.Frames s i n) (p : Nat.Primes)

lemma etAt_galois [IsAlgClosed L] (ht : (Sp.map (algebraMap K L)).pt (Sp.pt t) = Sp.pt s) :
    ∃ b : Basis n ℚ_[p] (B.ET p i), (∀ j, b j = f.etLift p i ht (r.b j)) ∧
      ∀ (σ : GalAt s) (τ : Gal(L/K)), (∀ x, σ.val (t x) = t (τ x)) →
        (r.etAt p σ).val = LinearMap.toMatrix b b ((galoisAlong hf τ).pullET p i) := by
  obtain ⟨b, hb⟩ := hf.etBasis r p ht
  refine ⟨b, congrFun hb, fun σ τ e => Expresses.unique ?_ (Expresses.toMatrix ..)
    b.linearIndependent⟩
  rw [hb]
  exact Along.expresses_etAt_two r p σ f f ht ht e _ (galois_sq τ)
    (hf.act_fac _ (galois_sq τ))


theorem exactAt [IsAlgClosure K L] (h : t.comp (algebraMap K L) = s)
    {ρ} (hρ : Reads r.lens p t ρ) : ExactAt r p t ρ := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  intro B f hf ht
  obtain ⟨b, hb, hb'⟩ := etAt_galois hf r p ht
  refine ⟨b, hb, fun τ => ?_⟩
  obtain ⟨σ, hσ⟩ := galAt_exists h τ
  rw [← hb' σ τ hσ]
  exact Matrix.ext fun i j => (stdEmb p).injective <| congrArg (fun M => M.val i j)
    (hρ σ τ hσ).symm

variable [EtCellContinuous.{0}] [EtFinite]

set_option maxHeartbeats 900000 in
theorem readable : Readable r.lens := by
  intro p L _ _ _ t h
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have : CharZero L := ⟨fun m n e => Nat.cast_injective (R := ℂ)
    (by simpa using congrArg t e)⟩
  have ht : (Sp.map (algebraMap K L)).pt (Sp.pt t) = Sp.pt s := by
    rw [Sp.map_pt, Sp.toRingHom_pt, h]
  have hf := A.isCart_bc (Sp.map (algebraMap K L))
  obtain ⟨b, -, hb⟩ := etAt_galois hf r p ht
  choose σ hσ using galAt_exists h
  let ρ : Gal(L/K) →* GL n ℚ_[p] := .mk' (fun τ => r.etAt p (σ τ)) (by
    intro τ δ
    apply Units.ext
    rw [Units.val_mul, hb _ _ (hσ τ), hb _ _ (hσ δ), hb _ _ (hσ _),
      ← LinearMap.toMatrix_comp, galois_mul]
    erw [Along.pullET, Along.pullEtTower_comp', Deep.ATower.Hom.comp_rat])

  refine ⟨ρ, ?_, ?_⟩
  · intro σ' τ h'
    rw [r.lens_et]
    exact congrArg _ (Units.ext ((hb σ' τ h').trans (hb _ _ (hσ τ)).symm))
  · have hc : Continuous (fun τ => (ρ τ).val) := by
      refine continuous_matrix fun j k =>
        (continuous_galois hf i p (b k) (b.coord j)).congr fun τ => ?_
      change _ = (r.etAt p (σ τ)).val j k
      rw [hb _ _ (hσ τ), LinearMap.toMatrix_apply]
      rfl
    exact Units.continuous_iff.mpr ⟨hc, (hc.comp continuous_inv).congr fun τ =>
      congrArg Units.val (map_inv ρ τ)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
