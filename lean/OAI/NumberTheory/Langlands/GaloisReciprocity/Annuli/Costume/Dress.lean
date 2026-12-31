module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume.Fine
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume.Show
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play.Vector

/-!
# Dress and wiring from local-field tapes
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume

open ArithmeticGeometry.Langlands

open Play Fits

variable (p : ℕ) [Fact p.Prime]
variable (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
variable [NormedAlgebra ℚ_[p] L]
variable {I : Type}

def zip0 (n) : Vec p n (Cells I L) ≃+ (I → Word L n) :=
  AddEquiv.trans { Equiv.curry I (Q L) (C p n) with map_add' := by intros; rfl }
    (AddEquiv.piCongrRight fun _ => unspool p L n)

lemma zip0_apply (n) (x : Vec p n (Cells I L)) (i) :
    zip0 p L n x i = unspool p L n (fun k => x (i, k)) := rfl

lemma zip0_eq_zero (n) (x : Vec p n (Cells I L)) (i) :
    zip0 p L n x i = 0 ↔ ∀ k, x (i, k) = 0 := by
  rw [zip0_apply, map_eq_zero_iff _ (unspool p L n).injective, funext_iff]
  rfl

lemma zip0_trim {m n} (h : m ≤ n) (x : Vec p n (Cells I L)) :
    zip0 p L m (vtrim p _ h x) = (fun i => Word.reduce h (zip0 p L n x i)) :=
  funext fun _ => (unspool_reduce p L h _).symm

variable {L} [Fintype I]

lemma zip_trim {m n} (e : Tape I L) (h : m ≤ n) (x) :
    zip m e (fun i => Word.reduce h (x i)) = (fun i => Word.reduce h (zip n e x i)) := by
  obtain ⟨_, r⟩ := Word.exists_redVec x
  exact Word.RedVec.unique (red_zip e fun i => (r i).reduce h) fun i => (red_zip e r i).reduce h

def wire (e : Tape I L) (n) : Vec p n (Cells I L) ≃+ (I → Word L n) :=
  (zip0 p L n).trans (zip n e).toAddEquiv

def rotation (v : Tape I L) (n) :=
  (wire p v n).trans (zip0 p L n).symm

lemma zip0_rotation (v : Tape I L) (n) (x) :
    zip0 p L n (rotation p v n x) = zip n v (zip0 p L n x) :=
  (zip0 p L n).apply_symm_apply _

def dress (v : Tape I L) : Dress p (Cells I L) where
  act := rotation p v
  commute {n m} h x := by
    apply (zip0 p L m).injective
    rw [zip0_trim, zip0_rotation, zip0_rotation, zip0_trim, zip_trim]

lemma wire_rotation (e v : Tape I L) (n) (x) :
    wire p e n (rotation p v n x) = wire p (v.trans e) n x := by
  change zip n e (zip0 p L n _) = zip n _ _
  rw [zip0_rotation, zip_trans]
  rfl

lemma approx_rotation [DecidableEq I] (v : Tape I L) {A : Matrix I I L} (h : ‖A‖ ≤ 1)
    (hv : ∀ x, v x = A *ᵥ x) (n) {ε : ℝ} (he : 0 < ε) :
    ∃ D : Matrix (Cells I L) (Cells I L) ℤ, ‖D.map (Int.castRingHom ℚ_[p]) - fine p A‖ ≤ ε ∧
      ∀ j, rotation p v n (Pi.single j 1) = (fun i => (D i j : C p n)) := by
  obtain ⟨D, hD, kD⟩ := fine_approx p h n he
  refine ⟨D, hD, ?_⟩
  rintro ⟨j, k⟩
  have s : Word.RedVec (Pi.single j (seed L k)) (zip0 p L n (Pi.single (j, k) 1)) := by
    intro i
    rcases eq_or_ne i j with rfl | h
    · rw [Pi.single_eq_same, zip0_apply]
      convert red_seed p L n k
      simp [Pi.single_apply]
    · rw [Pi.single_eq_of_ne h, (zip0_eq_zero ..).mpr]
      · exact .zero
      · intro l
        simp [h]
  apply (zip0 p L n).injective
  rw [zip0_rotation]
  apply (red_zip v s).unique
  rw [hv]
  intro i
  rw [zip0_apply, unspool_cast]
  simpa using kD i j k

open Filter Topology

lemma rot_local (v : Gp p → Tape I L) (hc : ∀ x, Continuous (fun g => v g x))
    (n : ℕ) (g : Gp p) :
    ∀ᶠ h in 𝓝 g, rotation p (v h) n = rotation p (v g) n := by
  have pos : 0 < (resChar L).val := (resChar L).prop.pos
  have pos' : 0 < (((resChar L).val : ℝ) ^ n)⁻¹ := by positivity
  have k (y) : ∀ᶠ h in 𝓝 g, zip n (v h) y = zip n (v g) y := by
    obtain ⟨x, r⟩ := Word.exists_redVec y
    filter_upwards [(hc x).continuousAt.eventually (Metric.closedBall_mem_nhds _ pos')] with h hh
    rw [(red_zip _ r).eq_iff (red_zip _ r), ←dist_eq_norm]
    exact hh
  filter_upwards [eventually_all.mpr k] with h hh
  have e : zip n (v h) = zip n (v g) := LinearEquiv.ext hh
  rw [rotation, rotation, wire, wire, e]

lemma factor_local {A : Type} (f : Gp p → A) (hc : ∀ g, ∀ᶠ h in 𝓝 g, f h = f g) :
    ∃ S : Finset (QpBar p), ∀ g h : Gp p, (∀ x ∈ S, g x = h x) → f g = f h := by
  have k : IsCompact {w : Gp p × Gp p | f w.1 ≠ f w.2} := by
    refine (isClosed_iff_frequently.mpr ?_).isCompact
    intro w hw
    obtain ⟨u, hu, h1, h2⟩ := (hw.and_eventually
      (((continuous_fst.continuousAt (x:=w)).eventually (hc _)).and
        (continuous_snd.continuousAt.eventually (hc _)))).exists
    exact fun e => hu (h1.trans (e.trans h2.symm))
  let U (x : QpBar p) := {w : Gp p × Gp p | w.1 x ≠ w.2 x}
  have op x : IsOpen (U x) := by
    refine (isClosed_eq ?_ ?_).isOpen_compl
    · exact continuous_fst.smul continuous_const
    · exact continuous_snd.smul continuous_const
  obtain ⟨S, hS⟩ := k.elim_finite_subcover U op (fun w hw => by
    by_contra e
    apply hw
    suffices w.1 = w.2 from congrArg f this
    exact AlgEquiv.ext fun x => by_contra fun h => e (Set.mem_iUnion.mpr ⟨x, h⟩))
  refine ⟨S, fun g h e => ?_⟩
  by_contra he
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hS (a:=(g, h)) he)
  obtain ⟨hx, kx⟩ := Set.mem_iUnion.mp hx
  exact kx (e x hx)

lemma bundle (v : Gp p → Tape I L) (hc : ∀ x, Continuous (fun g => v g x)) (n : ℕ) :
    ∃ S : Finset (QpBar p), ∀ g h : Gp p, (∀ x ∈ S, g x = h x) →
      (dress p (v g)).act n = (dress p (v h)).act n :=
  factor_local p _ (rot_local p v hc n)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume
