module

public import OAI.NumberTheory.RankCircuits.W.Branch
public import OAI.NumberTheory.RankCircuits.WAPI
import OAI.LinearAlgebra.TensorProduct.Induction

public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField
open scoped TensorProduct Pointwise

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

namespace Spectrum
variable {S : Scene} {α : Type}

namespace Model

variable (M : Model S (Cp p)) (F : Frame S)

lemma oe_eq (U : Set F.M) :
    M.oe (K:=K) F U = Over.lmap (M.wact.e F U).toAddMonoidHom :=
  AddMonoidHom.ext fun _ =>
    Over.ext (RingOfIntegers.basis K) fun _ => by simp [coord_oe]

@[simp] lemma oe_tmul (U : Set F.M) (x : W p M.A) (y : 𝓞 K) :
    M.oe F U (x ⊗ₜ y) = M.wact.e F U x ⊗ₜ y := by simp [M.oe_eq]

lemma oe_inter {U V : Set F.M} (hU : IsCell U) (hV : IsCell V) (x : Over K (W p M.A)) :
    M.oe F U (M.oe F V x) = M.oe F (U ∩ V) x :=
  Over.ext (RingOfIntegers.basis K) fun _ => by
    simp only [coord_oe, M.wact.inter F hU hV]


lemma oe_scalar_mul (U : Set F.M) (c : Over K (Ainf p)) (x : Over K (W p M.A)) :
    M.oe F U (Over.map (W.scalar M.A) c * x) =
      Over.map (W.scalar M.A) c * M.oe F U x := by
  induction c using TensorProduct.inductionWithZero with
  | zero => simp
  | add _ _ h g => simp [add_mul,h,g]
  | tmul a b =>
    induction x using TensorProduct.inductionWithZero with
    | zero => simp
    | add _ _ h g => simp only [map_add,mul_add,h,g]
    | tmul d e =>
      rw [Over.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        M.oe_tmul, M.oe_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      have eq := (M.wact.e F U).map_smul a d
      simp only [Algebra.smul_def,M.algebraMap_apply] at eq
      rw [eq]

lemma oe_ofR_mul (U : Set F.M) (c : 𝓞 K) (x : Over K (W p M.A)) :
    M.oe F U (Over.ofR _ c * x) = Over.ofR _ c * M.oe F U x := by
  simpa using M.oe_scalar_mul F U (Over.ofR _ c) x

end Model

end Spectrum

namespace WPrism

variable {v : FinEmb K p} {J : ℤ} (P : WPrism v J)
variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

lemma overMap_eq (x : P.T) :
    P.overMap A x = Over.map (W.scalar A) (Over.map P.map x) := by
  rw [Over.map_map]
  rfl


variable [IsGalois ℚ K]

lemma mem_branch_self (j : Shift J) (n : ℕ) (x : Over K (W p A)) :
    x ∈ W.branch v j.val ^ n ↔ P.overMap A (P.β (j,1)) ^ n ∣ x :=
  P.mem_branch_pow (j,1) n x

/-- A test for any one tag using station's central polynomial. -/
lemma mem_branch_self_test (j : Shift J) (n : ℕ) (c : P.T)
    (hc : Over.ofL K (P.Xi j) ^ n = P.β (j,1) ^ n * c) (x : Over K (W p A)) :
    x ∈ W.branch v j.val ^ n ↔
      Over.ofL K (P.wmap A (P.Xi j)) ^ n ∣ P.overMap A c * x := by
  rw [P.mem_branch_self]
  have e : Over.ofL K (P.wmap A (P.Xi j)) ^ n =
      P.overMap A c * P.overMap A (P.β (j,1)) ^ n := by
    rw [mul_comm, ← map_pow (P.overMap A), ← map_mul, ← hc, map_pow, overMap, Over.map_ofL]
  have hr := (Over.regular_ofL K (P.Xi_regular (A:=A) j)).pow n
  rw [e] at hr ⊢
  constructor
  · exact mul_dvd_mul_left _
  · rintro ⟨z,hz⟩
    exact ⟨z, hr.of_mul_left.left (by simpa [mul_assoc] using hz)⟩

end WPrism


namespace Spectrum
variable {S : Scene} {α γ : Type}

namespace World
variable (w : World S p α)

lemma overVal_const (c : Over K (Ainf p)) :
    w.overVal (fun _ => c) = Over.map (W.scalar w.M.A) c :=
  Over.ext (RingOfIntegers.basis K) fun i => by
    rw [coord_overVal, Over.coord_map, ← w.M.algebraMap_apply]
    exact w.x.wval.commutes _

lemma signal_eq (f : α → 𝓞 K) :
    w.signal f = w.overVal (fun a => Over.ofR _ (f a)) :=
  Over.ext (RingOfIntegers.basis K) fun _ => by simp [coord_signal, coord_overVal]

lemma signal_const (c : 𝓞 K) :
    w.signal (fun _ => c) = Over.ofR _ c := by
  rw [signal_eq,overVal_const,Over.map_ofR]

lemma signal_map (f : α → γ) (g : γ → 𝓞 K) :
    (w.map f).signal g = w.signal (g ∘ f) :=
  Over.ext (RingOfIntegers.basis K) fun _ => by
    rw [coord_signal]
    refine Eq.trans ?_ (w.coord_signal _ _ _).symm
    exact w.x.wval_map ..

lemma tag_map (f : α → γ) (g : γ → 𝓞 K) (v : FinEmb K p) (F : Frame S) (U) (n) :
    (w.map f).Tag F U v n g ↔ w.Tag F U v n (g ∘ f) := by rw [Tag,signal_map]; rfl


variable {w} {v : FinEmb K p} {F : Frame S} {U : Set F.M}
variable [IsGalois ℚ K]

private abbrev j0 : WPrism.Shift 0 := ⟨0,le_rfl⟩

private lemma tag_test (P : WPrism v 0) (n : ℕ) (c : P.T)
    (hc : Over.ofL K (P.Xi j0) ^ n = P.β (j0,1) ^ n * c)
    (f : α → 𝓞 K) :
    w.Tag F U v n f ↔ ∀ i, w.Xi n F U
      (fun a => Over.coord (RingOfIntegers.basis K) i
        (Over.map P.map c * Over.ofR _ (f a))) := by
  have h := P.mem_branch_self_test j0 n c hc (w.M.oe F U (w.signal f))
  rw [P.overMap_eq, ← w.M.oe_scalar_mul, ← w.overVal_const,
    w.signal_eq, ← map_mul, ← map_pow, Over.ofL_dvd (RingOfIntegers.basis K)] at h
  have hd (x : W p w.M.A) :
      P.wmap w.M.A (P.Xi j0) ^ n ∣ x ↔ W.scalar w.M.A (W.xi p) ^ n ∣ x := by
    have hs (z : W p w.M.A) : P.wmap _ (P.Xi j0) ∣ z ↔ W.scalar _ (W.xi p) ∣ z := by
      rw [P.Xi_dvd, W.xi_dvd]
    exact ⟨dvd_trans (pow_dvd_pow_of_dvd ((hs _).mp dvd_rfl) _),
      dvd_trans (pow_dvd_pow_of_dvd ((hs _).mpr dvd_rfl) _)⟩
  simp only [hd,Model.coord_oe,coord_overVal] at h
  rw [Tag, w.signal_eq]
  exact h


variable [PrismAPI]

lemma Carries.tag {w' : World S p γ} {n} {f : α → 𝓞 K} {g : γ → 𝓞 K}
    (h : w.Carries f w' g) (hu : IsCell U) (hb : HBd U) :
    w.Tag F U v n f → w'.Tag F U v n g := by
  obtain ⟨P,_⟩ := PrismAPI.fine v 0 1 one_pos
  have hd : P.β (j0,1) ∣ Over.ofL K (P.Xi j0) := by
    rw [← P.prod_beta]
    exact Finset.dvd_prod_of_mem (fun σ => P.β (j0,σ)) (Finset.mem_univ _)
  obtain ⟨c,hc⟩ := pow_dvd_pow_of_dvd hd n
  rw [tag_test P n c hc, tag_test P n c hc]
  intro hf i
  exact h.xi n F U hu hb
    (fun y => Over.coord (RingOfIntegers.basis K) i
      (Over.map P.map c * Over.ofR _ y)) (hf i)

theorem tagRules : TagRules S p := ⟨fun h => h.tag⟩


lemma Tag.subcell {n} {f : α → 𝓞 K} (hf : w.Tag F U v n f)
    {V} (hU : IsCell U) (hV : IsCell V) (h : V ⊆ U) :
    w.Tag F V v n f := by
  obtain ⟨P,_⟩ := PrismAPI.fine v 0 1 one_pos
  obtain ⟨z,hz⟩ := (P.mem_branch_self j0 n _).mp hf
  apply (P.mem_branch_self j0 n _).mpr
  rw [← Set.inter_eq_self_of_subset_left h, ← w.M.oe_inter F hV hU, hz,
    ← map_pow, P.overMap_eq, w.M.oe_scalar_mul]
  exact dvd_mul_right _ _

lemma tag_mul_cancel {c : 𝓞 K} (hc : c ≠ 0) (n) (f : α → 𝓞 K) :
    w.Tag F U v n (fun a => c * f a) ↔ w.Tag F U v n f := by
  obtain ⟨P,_⟩ := PrismAPI.fine v 0 1 one_pos
  simp only [Tag]
  have h (x : Over K (W p w.M.A)) := P.mem_branch_self j0 n x
  dsimp only [j0] at h
  rw [show (fun a => c * f a) = (fun _ => c) * f from rfl, map_mul, signal_const,
    w.M.oe_ofR_mul, h, h]
  constructor
  · intro hx
    apply P.beta_cancel _ (Over.ofR _ c)
    · rw [P.eval_ofR]
      exact (map_ne_zero _).mpr ((map_ne_zero _).mpr (fun e => hc (Subtype.ext e)))
    · simpa [WPrism.overMap] using hx
  · exact fun hx => dvd_mul_of_dvd_right hx _

end World

end Spectrum


namespace W
variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

@[expose] def overPhi (i : ℤ) : Over K (W p A) →+* Over K (W p A) :=
  Over.map (phi i).toRingHom

omit [NumberField K] in
lemma overPhi_neg (i) (x : Over K (W p A)) :
    overPhi (-i) (overPhi i x) = x := by
  induction x using TensorProduct.inductionWithZero with
  | tmul a b => simp [overPhi, phi_phi]
  | _ => simp_all

omit [NumberField K] in
lemma overPhi_eval (v : FinEmb K p) (i j) (x : Over K (W p A)) :
    branchEval v j (overPhi i x) = branchEval v (j+i) x := by
  induction x using TensorProduct.inductionWithZero with
  | tmul a b => simp [overPhi]
  | _ => simp_all

omit [NumberField K] in
private lemma overPhi_branch_imp {v : FinEmb K p} {j n} {x : Over K (W p A)} (i)
    (h : x ∈ branch v (j+i) ^ n) :
    overPhi i x ∈ branch v j ^ n := by
  have e : Ideal.map (overPhi i) (branch (A:=A) v (j+i)) ≤ branch v j := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rwa [Ideal.mem_comap, mem_branch, overPhi_eval, ← mem_branch]
  exact (pow_le_pow_left' e n) (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h)


omit [NumberField K] in
lemma overPhi_branch (v : FinEmb K p) (i j n) (x : Over K (W p A)) :
    overPhi i x ∈ branch v j ^ n ↔ x ∈ branch v (j+i) ^ n := by
  refine ⟨fun h => ?_,overPhi_branch_imp _⟩
  rw [← overPhi_neg i x]
  exact overPhi_branch_imp _ (by simpa)

end W

namespace Spectrum

variable {S : Scene} {α : Type} (M : Model S (Cp p)) (w : World S p α)

lemma Model.oe_phi (F : Frame S) {U} (h : IsCell U) (i : ℤ) (x : Over K (W p M.A)) :
    W.overPhi i (M.oe F U x) = M.oe F (((p.val:ℝ)^i) • U) (W.overPhi i x) := by
  induction x using TensorProduct.inductionWithZero with
  | tmul a b => simp [W.overPhi, M.phi_e F h]
  | _ => simp_all

@[simp] lemma World.overPhi_signal (f : α → 𝓞 K) (i) :
    W.overPhi i (w.signal f) = w.signal f :=
  Over.ext (RingOfIntegers.basis K) fun _ => by
    simp [W.overPhi, coord_signal, Model.Symbol.phi_wval]

lemma World.tag_iff_shift (F : Frame S) {U} (h : IsCell U) (v : FinEmb K p)
    (n : ℕ) (i : ℤ) (f : α → 𝓞 K) :
    w.Tag F (((p.val:ℝ)^i) • U) v n f ↔
      w.M.oe F U (w.signal f) ∈ W.branch v i ^ n := by
  simpa only [w.M.oe_phi F h, overPhi_signal, Tag, zero_add] using
    W.overPhi_branch v i 0 n (w.M.oe F U (w.signal f))

end Spectrum

end OAI.NumberTheory.RankCircuits
