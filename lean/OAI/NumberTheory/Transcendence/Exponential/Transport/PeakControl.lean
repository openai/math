module

import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

public import OAI.NumberTheory.Transcendence.Exponential.Transport.GridJet
public import OAI.NumberTheory.Transcendence.Exponential.Transport.Drive
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds
import OAI.NumberTheory.Transcendence.Shared.Grid.Carry

/-!
# Peak drive control

For a peak-letter pair we drive on that pair plus one unit slot. Commands
are elementary shears by positive and negative coordinate steps, small and
large. Sheet frames are shears by arbitrary vectors modulo level.

We provide:
* projection, panel, excitation;
* terminal tiling using the low digits of the transported frame label,
  with buffer for the terminal bandwidth;
* request for the Fourier multiplier at each shear in a prescribed view:
  a polynomial matrix in letter variables obtained from a formal shear.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive

open Matrix Groups Filter

variable {ι A A' : Type} [DecidableEq ι] [Fintype ι] [CommRing A] [CommRing A']

def smat (q : ι → A) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) A :=
  fromBlocks 1 (replicateCol Unit q) 0 1

lemma smat_add (q r : ι → A) : smat (q + r) = smat q * smat r := by
  simp [smat,fromBlocks_multiply,add_comm]

omit [Fintype ι] in
lemma smat_zero : smat (0 : ι → A) = 1 := by
  simp [smat]

omit [Fintype ι] in
lemma map_smat (φ : A →+* A') (q : ι → A) :
    (smat q).map φ = smat (φ ∘ q) := by
  simp [smat,fromBlocks_map]
  rfl

/-- Elementary shear GL on letter ⊕ unit. -/
def shear (q : ι → A) : GL (ι ⊕ Unit) A where
  val := smat q
  inv := smat (-q)
  val_inv := by rw [← smat_add, add_neg_cancel, smat_zero]
  inv_val := by rw [← smat_add, neg_add_cancel, smat_zero]

lemma shear_add (q r : ι → A) : shear (q + r) = shear q * shear r :=
  Units.ext (smat_add q r)

lemma shear_neg (q : ι → A) : shear (-q) = (shear q)⁻¹ := Units.ext rfl

lemma igl_shear (q : ι → ℤ) :
    igl A (shear q) = shear (ivec A q) :=
  Units.ext (map_smat _ _)

def augmented (T : GL ι A) : GL (ι ⊕ Unit) A :=
  glSum (T, 1)

lemma map_augmented (φ : A →+* A') (T : GL ι A) :
    GeneralLinearGroup.map φ (augmented T) =
      augmented (GeneralLinearGroup.map φ T) := by
  rw [augmented,map_glSum,map_one]; rfl

lemma augmented_shear (T : GL ι A) (q : ι → A) :
    augmented T * shear q = shear (T.val *ᵥ q) * augmented T := by
  apply Units.ext
  simp only [augmented,shear,smat,Units.val_mul,glSum_val,Units.val_one,
    fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_one,Matrix.one_mul,add_zero,zero_add]
  rfl

lemma dress_shear (T : GL ι ℂ) (q : ι → ℤ) :
    dress (augmented T) (shear q) = shear (T.val *ᵥ ivec ℂ q) := by
  change augmented T * igl ℂ (shear q) * _ = _
  rw [igl_shear, augmented_shear, mul_inv_cancel_right]

variable {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime] (X : Pair K p ι)
  {ℓ : Nat.Primes}

def auxPair : Pair K p (ι ⊕ Unit) := X.sum (.trivial K p Unit)

lemma auxPair_pass (δ σ : GK K) :
    (auxPair X).pass ℓ δ σ = augmented (X.pass ℓ δ σ) := by
  rw [auxPair,Pair.sum_pass,Pair.trivial_pass]; rfl

lemma auxPair_passMod (m) (δ σ : GK K) :
    (auxPair X).passMod ℓ m δ σ = augmented (X.passMod ℓ m δ σ) := by
  rw [Pair.passMod,auxPair_pass,map_augmented]; rfl

def extract : Matrix ι (ι ⊕ Unit) ℤ := fromCols 1 0

lemma extract_eq (T : GL ι A) :
    imat A extract * (augmented T).val = T.val * imat A extract := by
  simp [imat,extract,fromCols_map,augmented,glSum_val,
    fromCols_mul_fromBlocks,mul_fromCols]

lemma projects : Projects (auxPair X) X extract ℓ :=
  ⟨extract_eq X.left.P, extract_eq X.right.P, extract_eq X.tr,
   fun δ σ => by rw [auxPair_pass]; exact extract_eq _⟩

def seed : ι ⊕ Unit → ℤ := Sum.elim 0 1

lemma seed_eq (T : GL ι A) :
    (augmented T).val *ᵥ ivec A seed = ivec A seed := by
  have e : ivec A (seed (ι := ι)) = (Sum.elim 0 1 : ι ⊕ Unit → A) := by
    ext (i|i) <;> simp [ivec,seed]
  simp [e,augmented,glSum_val,fromBlocks_mulVec_sumElim]

lemma fixed_seed : Fixed (auxPair X) ℓ seed :=
  ⟨seed_eq X.left.P, seed_eq X.right.P, seed_eq X.tr,
   fun δ σ => by rw [auxPair_pass]; exact seed_eq _⟩

lemma extract_seed (q : ι → ℤ) :
    extract *ᵥ ((shear q).val *ᵥ seed) = q := by
  simp [shear,seed,smat,extract,fromBlocks_mulVec_sumElim]
  ext i; simp [mulVec,dotProduct]

variable (S : Scale ℓ)

def weight : ι ⊕ Unit → ℕ := Sum.elim 1 0

omit [Fintype ι] in
lemma smat_box (c : ℕ) (q : ι → ℤ)
    (h : ∀ i, (q i).natAbs ≤ S.s ^ c * S.M) :
    S.MatInBox weight c (smat q) := by
  have hs : 1 ≤ S.s ^ c := one_le_pow₀ S.s_pos
  rintro (i|i) (j|j)
  · by_cases hij : i = j
    · simpa [smat,weight,hij] using le_mul_of_one_le_left (Nat.zero_le S.M) hs
    · simp [smat,hij]
  · simpa [smat,weight] using h i
  · simp [smat]
  · simpa [smat,weight] using hs

lemma shear_box (c : ℕ) (q : ι → ℤ)
    (h : ∀ i, (q i).natAbs ≤ S.s ^ c * S.M) :
    S.Box weight c (shear q) :=
  ⟨smat_box S c q h, smat_box S c (-q) (by simpa)⟩

abbrev Cmd (ι : Type) := ι × Bool × Bool

def cap (ι : Type) [Fintype ι] := 16 + Fintype.card (Cmd ι)

/-- Direction, high?, negative? -/
def step (i : Cmd ι) : ι → ℤ :=
  let x : ℤ := if i.2.1 then S.M else 1
  let q := Pi.single i.1 x
  if i.2.2 then -q else q

omit [Fintype ι] in
lemma step_bound (i : Cmd ι) (j : ι) : (step S i j).natAbs ≤ S.M := by
  simp only [step]
  split <;> simp only [Pi.neg_apply, Int.natAbs_neg, Pi.single_apply] <;>
    split_ifs <;> simp [show 1 ≤ S.M from S.M_pos]

lemma step_norm (i : Cmd ι) :
    ‖ivec ℂ (step S i)‖ ≤ S.M := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  simpa [ivec] using (Nat.cast_le (α := ℝ)).mpr (step_bound S i j)

abbrev Sheet (ι : Type) := Label ι ℓ S.level

def panel : Panel (ι ⊕ Unit) S (Sheet S ι) (Cmd ι) where
  frame := shear
  g i := shear (step S i)
  move i := Equiv.addLeft (ivec _ (step S i))

lemma card_sheet : Fintype.card (Sheet S ι) = S.s ^ (S.L * Fintype.card ι) := by
  rw [Fintype.card_fun,ZMod.card,pow_mul,← S.N_eq]

lemma valid : (panel S).Valid weight (cap ι) (S.L * Fintype.card ι)
    (J := ι ⊕ Unit) where
  card := (card_sheet S).le
  num := Nat.le_add_left _ _
  box i := shear_box S _ _ fun j => (step_bound S i j).trans
    (le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ S.s_pos))
  inverse i := by
    let j := (i.1, i.2.1, !i.2.2)
    have h : step S j = - step S i := by
      rcases i with ⟨i,x,_|_⟩ <;> simp [step,j]
    use j
    simp only [panel,h,shear_neg,true_and]
    rw [Equiv.Perm.inv_def,Equiv.addLeft_symm]
    exact congrArg _ (by ext; simp [ivec])
  compat i h := by
    simp only [panel,igl_shear]
    exact shear_add _ _

lemma excite_step (i : Cmd ι) :
    CanExcite (auxPair X) S extract weight (cap ι) (panel S).g (step S i) := by
  have hc : 1 ≤ cap ι := by unfold cap; omega
  refine ⟨Unit,inferInstance,by simpa, fun _ => seed, fun _ => fixed_seed X,
    fun _ => ?_, fun _ => [i], fun _ => hc, ?_⟩
  · rintro (j|j)
    · simp [seed]
    · simpa [seed,weight] using (one_le_pow₀ (n := cap ι) S.s_pos)
  · simpa [panel] using extract_seed (step S i)

lemma excites :
    Excites (auxPair X) S extract weight 1 (cap ι) (panel S).g where
  low i := excite_step X S (i,false,false)
  high i := by rw [pow_one]; exact excite_step X S (i,true,false)

/-! ### Terminal tiles -/

def band := S.s ^ (S.B + 15)
def side := S.s ^ (S.B + 16)

lemma side_pos : 0 < side S := pow_pos S.s_pos _

lemma side_eq : side S = band S * S.s := pow_succ _ _

lemma side_dvd (h : S.B + 16 ≤ S.L) : side S ∣ S.N :=
  S.N_eq.symm ▸ pow_dvd_pow _ h

variable (G : GL ι (ZMod S.N))

def digit (h : Sheet S ι) (i : ι) : ℤ :=
  ((G.val *ᵥ h) i |>.val : ℤ) % side S

def tile (h : Sheet S ι) := shear (digit S G h)

lemma tile_box (h : Sheet S ι) : S.Box weight (cap ι) (tile S G h) := by
  refine shear_box S _ _ fun i => ?_
  have hside := side_pos S
  have h₁ : 0 ≤ digit S G h i := Int.emod_nonneg _ (by positivity)
  have h₂ : digit S G h i < side S := Int.emod_lt_of_pos _ (by positivity)
  have h₃ : side S ≤ S.s ^ cap ι * S.M := by
    rw [Scale.M,← pow_add]
    exact pow_le_pow_right₀ S.s_pos (by unfold cap; omega)
  omega

/-- One-sided interior; terminal frequencies need only nonnegative coordinates. -/
def interior (h : Sheet S ι) : Prop :=
  ∀ i, digit S G h i + band S < side S

lemma boundary_card [DecidablePred (interior S G)] (h : S.B + 16 ≤ S.L) :
    (Fintype.card {h // ¬ interior S G h} : ℝ) ≤
      Fintype.card ι * (3 / S.s : ℝ) * Fintype.card (Sheet S ι) := by
  let w (_ : ι) := (band S : ℤ)
  let π : Equiv.Perm (Sheet S ι) := Equiv.addRight ((G⁻¹).val *ᵥ ivec _ w)
  refine Carry.many π (G.val *ᵥ ·) (fun _ => w) ?_ (fun _ => rfl) (fun _ => side S)
    (fun _ => side_pos S) (fun _ => Nat.le_of_dvd S.N_pos (side_dvd S h)) ?_ ?_
  · intro x i
    dsimp only [π, Equiv.coe_addRight]
    rw [mulVec_add, mulVec_mulVec,Units.mul_inv,one_mulVec]
    rfl
  · intro x i
    have hs : (S.s:ℝ) ≠ 0 := by exact_mod_cast S.s_pos.ne'
    simp [side_eq,w]
    field_simp
    exact le_rfl
  · exact fun x he i => (he i).symm.trans_lt (Carry.low_lt (side_pos S) _)

private lemma digit_step {n m : ℕ} [NeZero n] (hm : 0 < m) (hd : m ∣ n)
    (x y : ZMod n) (q : ℤ) (hq : 0 ≤ q)
    (h : q + ((x.val:ℤ) % m) < m) (he : y = q + x) :
    (y.val:ℤ) % m = q + ((x.val:ℤ) % m) := by
  have e : (y.val:ℤ) ≡ q + x.val [ZMOD (m:ℤ)] := by
    refine Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hd) ?_
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa using he
  rw [show _ = _ from e.trans ((Int.mod_modEq (x.val:ℤ) m).symm.add_left q)]
  exact Int.emod_eq_of_lt (add_nonneg hq (Int.emod_nonneg _ (by positivity))) h

lemma tile_step (h : S.B + 16 ≤ S.L)
    (q : ι → ℤ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ band S)
    (x y : Sheet S ι) (hx : interior S G x)
    (he : G.val *ᵥ y = ivec _ q + G.val *ᵥ x) :
    tile S G y * (tile S G x)⁻¹ = shear q ∧
    (panel S).center (tile S G) (augmented G) y =
      (panel S).center (tile S G) (augmented G) x := by
  have e : tile S G y = shear q * tile S G x := by
    rw [tile,tile,← shear_add]
    congr 1
    funext i
    exact digit_step (side_pos S) (side_dvd S h) _ _ _ (hq i).1
      ((add_le_add_left (hq i).2 _).trans_lt ((add_comm _ (digit S G x i)).trans_lt (hx i)))
      (congrFun he i)
  refine ⟨by rw [e,mul_inv_cancel_right], ?_⟩
  simp only [Panel.center,panel]
  rw [mul_assoc,augmented_shear,he,shear_add,mul_assoc (shear _),
    ← augmented_shear,e,map_mul,igl_shear,_root_.mul_inv_rev,mul_assoc,
    inv_mul_cancel_left,← mul_assoc]

/-! ### The user ticket -/

open PolyAction MatrixApprox MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {Y : Type} [DecidableEq Y] [Fintype Y] {X : Pair K p ι}
  (v : View (auxPair X) Y) (d : ℕ)

private def formal (R : Type) [CommRing R] :
    Matrix (Mon Y d) (Mon Y d) (MvPolynomial ι R) :=
  v.rep d (smat MvPolynomial.X)

private lemma map_formal (σ : MvPolynomial ι A →+* A') :
    (formal v d A).map σ = v.rep d (smat (σ ∘ MvPolynomial.X)) := by
  rw [formal,v.map_rep,map_smat]

private lemma map_formal_entry (σ : A →+* A') (i j) :
    (formal v d A i j).map σ = formal v d A' i j := by
  have h := map_formal v d (MvPolynomial.map σ)
  rw [show MvPolynomial.map σ ∘ MvPolynomial.X = (MvPolynomial.X : ι → _) from
    funext fun _ => map_X ..] at h
  exact congrArg (fun M => M i j) h

private lemma formal_integral (i j) (m) :
    IsIntegral ℤ (coeff m (formal v d qbar i j)) := by
  rw [← map_formal_entry _ _ (algebraMap ℤ qbar)]
  erw [coeff_map_apply]
  exact isIntegral_algebraMap

private lemma promoted_prop (P : MvPolynomial ι A → Prop)
    (h₀ : P 0) (h₁ : P 1) (hx : ∀ i, P (MvPolynomial.X i)) (i j) :
    P (v.promote (smat MvPolynomial.X) i j) := by
  rcases v.entries (smat (A := MvPolynomial ι A) MvPolynomial.X) i j with
    h|h|⟨a,b,h⟩ <;> rw [h]
  · exact h₀
  · exact h₁
  · rcases a with a | a <;> rcases b with b | b
    · by_cases e : a = b
      · simpa [smat,e] using h₁
      · simpa [smat,e] using h₀
    · exact hx a
    · exact h₀
    · simpa [smat] using h₁

private lemma formal_degree (i j) :
    (formal v d qbar i j).totalDegree ≤ d :=
  (totalDegree_affMat_le
    (promoted_prop v (A := qbar) (fun p => p.totalDegree ≤ 1) (by simp) (by simp) (by simp))
    (b := 0) (by simp) i j).trans (by simp)

private lemma formal_house (σ : qbar →+* ℂ) (i j) (m) :
    ‖σ (coeff m (formal v d qbar i j))‖ ≤ ((Fintype.card Y + 1 : ℝ)*1)^d := by
  rw [← coeff_map,map_formal_entry]
  exact (norm_coeff_le ..).trans (norm_affMat_le le_rfl
    (promoted_prop v (fun p => ‖p‖ ≤ 1) (by simp) (by simp) (by simp))
    (by simp) i j)

private lemma formal_compatible (ρ : qbar →+* ℂ_[p])
    (t : Ticket ι (Mon Y d) d) (ht : t.r = formal v d qbar) :
    t.Compatible ρ X.tr.val (v.gauge d) := by
  let T := GeneralLinearGroup.map (C (σ := ι)) X.tr
  let f := MvPolynomial.map (σ := ι) ρ
  let g := (Jet.turn X.tr.val).toRingHom.comp f
  have hf : f ∘ MvPolynomial.X = MvPolynomial.X := funext fun _ => map_X ..
  have hg : g ∘ MvPolynomial.X = T.val *ᵥ MvPolynomial.X := by
    unfold g T
    rw [RingHom.coe_comp,Function.comp_assoc,hf]
    ext1 i
    change bind₁ (affine X.tr.val 0) (MvPolynomial.X i) =
      ((X.tr.val.map C) *ᵥ MvPolynomial.X) i
    simp [affine,mulVec,dotProduct]
  change _ * t.r.map f = t.r.map g * _
  rw [ht,map_formal,map_formal,hf,hg]
  refine v.gauge_intertwine _ _ ?_
  have e : (auxPair X).tr.val.map C = (augmented T).val :=
    congrArg Units.val (map_augmented C X.tr)
  rw [e]
  exact congrArg Units.val (augmented_shear T _)

private lemma formal_multiplier (t : Ticket ι (Mon Y d) d) (ht : t.r = formal v d qbar)
    (W : Drive.Vertex K ι) (q : ι → ℤ) :
    t.multiplier W (ivec ℂ q) = v.rep d (dress (augmented W.P) (shear q)).val := by
  let σ := (eval (W.P.val *ᵥ ivec ℂ q)).comp (MvPolynomial.map (algebraMap qbar ℂ))
  change t.r.map σ = _
  rw [ht,map_formal,dress_shear]
  rw [show σ ∘ MvPolynomial.X = W.P.val *ᵥ ivec ℂ q from funext fun i => by simp [σ]]
  rfl

private lemma eventually_pow (C : ℝ) (h : 0 ≤ C) :
    ∀ᶠ d : ℕ in atTop, C^d ≤ Real.exp ((d:ℝ)^2) := by
  filter_upwards [((Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop C))] with d hd
  rw [sq,Real.exp_nat_mul]
  exact pow_le_pow_left₀ h hd _

omit [DecidableEq Y] in
private lemma eventually_aff (T : Matrix Y Y ℂ_[p]) :
    ∀ᶠ d : ℕ in atTop, MatSmall ((d:ℝ)^2) (affMat d T 0) := by
  obtain ⟨M,hM⟩ := Finite.exists_le (fun ij : Y × Y => ‖T ij.1 ij.2‖)
  have h : 1 ≤ max 1 M := le_max_left ..
  filter_upwards [eventually_pow ((Fintype.card Y + 1 : ℝ)*max 1 M) (by positivity)]
    with d hd
  intro i j
  exact (norm_affMat_le h (fun i j => (hM (i,j)).trans (le_max_right ..))
    (by simp) i j).trans hd


/-- Fit to view, and gauge smallness (for propagating p-adic errors). -/
structure Fits (ρ : qbar →+* ℂ_[p]) (t : Ticket ι (Mon Y d) d) : Prop where
  compatible : t.Compatible ρ X.tr.val (v.gauge d)
  multiplier (W : Drive.Vertex K ι) (q : ι → ℤ) :
    t.multiplier W (ivec ℂ q) = v.rep d (dress (augmented W.P) (shear q)).val
  gauge : MatSmall ((d:ℝ)^2) (v.gauge d).val
  inverse : MatSmall ((d:ℝ)^2) ((v.gauge d)⁻¹).val

lemma eventually_fits (ρ : qbar →+* ℂ_[p]) :
    ∀ᶠ d in atTop, ∃ t, Fits v d ρ t := by
  filter_upwards [eventually_pow ((Fintype.card Y + 1 : ℝ)*1) (by positivity),
    eventually_aff v.D.val, eventually_aff (v.D⁻¹).val] with d he hg hi
  let t : Ticket ι (Mon Y d) d :=
    { r := formal v d qbar
      degree := formal_degree v d
      small := fun i j => {
        degree := by exact_mod_cast (formal_degree v d i j).trans (Nat.le_self_pow (by decide) d)
        integral := formal_integral v d i j
        house := fun σ m => (formal_house v d σ i j m).trans he }
      fixed := map_formal_entry v d }
  exact ⟨t,formal_compatible v d ρ t rfl,formal_multiplier v d t rfl,hg,
    by rwa [v.gauge_inv_val]⟩


/-! ### Primal shifts and localization -/

lemma rank_of_mask {H J L : Type} [Field L] [Fintype H] [Fintype J]
    (P : H → Prop) [DecidablePred P]
    {η : ℝ} (hp : (Fintype.card {x // ¬ P x} : ℝ) ≤ η * Fintype.card H)
    {M : Matrix (H × J) (H × J) L}
    (h : ∀ i j, P j.1 → M i j = 0) :
    LowRank (η * Fintype.card (H × J)) M := by
  refine (LowRank.of_cols (fun j => ¬ P j.1) (fun i j e => h i j (not_not.mp e))).mono ?_
  let e : {j : H × J // ¬ P j.1} ≃ {x // ¬ P x} × J :=
    ⟨fun j => (⟨j.1.1,j.2⟩,j.1.2), fun a => ⟨(a.1,a.2),a.1.2⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_prod,Fintype.card_prod,
    Nat.cast_mul,Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp (by positivity)

/-- Move output label by q in G coordinates, acting on register by M. -/
def shiftMatrix {J : Type} (q : ι → ℤ) (M : Matrix J J ℂ) :
    Matrix (Sheet S ι × J) (Sheet S ι × J) ℂ :=
  of fun (y,j) (x,k) =>
    if G.val *ᵥ y = ivec _ q + G.val *ᵥ x then M j k else 0

def primal {J : Type} (t : Ticket ι J S.deg) (W : Drive.Vertex K ι)
    (q : ι → ℤ) : Matrix (Sheet S ι × J) (Sheet S ι × J) ℂ :=
  shiftMatrix S G q (t.multiplier W (ivec ℂ q))

variable {ρ : qbar →+* ℂ_[p]} {t : Ticket ι (Mon Y S.deg) S.deg}
  (ht : Fits v S.deg ρ t)

include ht

lemma primal_ref (i : Cmd ι) :
    primal S 1 t X.left (step S i) = (panel S).ideal v i := by
  ext ⟨y,j⟩ ⟨x,k⟩
  simp only [primal,shiftMatrix,ht.multiplier,Units.val_one,one_mulVec]
  rfl

def edge (x y : Sheet S ι) :=
  v.rep S.deg
    (dress (auxPair X).right.P (tile S G y * (tile S G x)⁻¹)).val

lemma primal_local (h : S.B + 16 ≤ S.L)
    (q : ι → ℤ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ band S)
    (x y : Sheet S ι) (hx : interior S G x) :
    ∃ z : ℂ,
      (z ≠ 0 →
        (panel S).center (tile S G) (augmented G) y =
          (panel S).center (tile S G) (augmented G) x) ∧
      ∀ j k, primal S G t X.right q (y,j) (x,k) =
        z * edge S G v x y j k := by
  simp only [primal,shiftMatrix,of_apply]
  split
  · rename_i he
    obtain ⟨et,ec⟩ := tile_step S G h q hq x y hx he
    refine ⟨1, fun _ => ec, fun j k => ?_⟩
    rw [one_mul,edge,et,ht.multiplier]
    rfl
  · exact ⟨0, by simp⟩

lemma primal_terminal (h : S.B + 16 ≤ S.L) {I : Type}
    (a : Finset I) (c : I → ℂ)
    (q : I → ι → ℤ) (hq : ∀ i ∈ a, ∀ j, 0 ≤ q i j ∧ q i j ≤ band S) :
    ∃ Z, (panel S).Localizes v (tile S G) (augmented G) Z ∧
      LowRank
        (Fintype.card ι * (3 / S.s : ℝ) * Fintype.card (S.State (Sheet S ι) Y))
        ((∑ i ∈ a, c i • primal S G t X.right (q i)) - Z) := by
  classical
  let M := ∑ i ∈ a, c i • primal S G t X.right (q i)
  use of (fun i j => if interior S G j.1 then M i j else 0)
  refine ⟨?_, rank_of_mask _ (boundary_card S G h)
    (fun i j hx => by rw [Matrix.sub_apply, of_apply, ite_eq_left hx]; exact sub_self _)⟩
  intro y x
  by_cases hx : interior S G x
  · simp only [of_apply, ite_eq_left hx]
    choose! z hz eq using fun i hi => primal_local S G v ht h (q i) (hq i hi) x y hx
    refine ⟨∑ i ∈ a, c i * z i, fun hn => ?_, fun j k => ?_⟩
    · obtain ⟨i,hi,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      exact hz i hi (right_ne_zero_of_mul hn)
    · dsimp only [M]
      rw [Finset.sum_mul,Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Matrix.smul_apply,smul_eq_mul,eq i hi,← mul_assoc]
      rfl
  · simp only [of_apply, ite_eq_right hx]
    exact ⟨0, by simp⟩

/-! ### Interface: reducing to single-ticket gate service -/

omit ht

section

variable {J : Type} [DecidableEq J] [Fintype J]
  (X) (ρ)
  (t : Ticket ι J S.deg) (B : GL J ℂ_[p]) (r : ℝ)

/-- Rank allowance. -/
def allowance (ι J : Type) [DecidableEq ι] [Fintype ι] [Fintype J] (r : ℝ) :=
  r * Fintype.card (Sheet S ι × J)

abbrev Gate (ι J : Type) :=
  Matrix (Sheet S ι × J) (Sheet S ι × J) qbar

def GateRef (a : Gate S ι J) (q : ι → ℤ) : Prop :=
  Arith.affineHeight (Function.uncurry a) ≤ (S.s : ℝ) ^ (S.B + 1) ∧
  Near (allowance S ι J r) (-((S.s : ℝ) ^ (S.B - 1)))
    (a.map qbar.val) (primal S 1 t X.left q)

def GateBridge (a b : Gate S ι J) (δ : GK K) : Prop :=
  Arith.affineHeight (Function.uncurry b) ≤ (S.s : ℝ) ^ (S.B + 10) ∧
  Near (allowance S ι J r) (-((S.s : ℝ) ^ (S.B + 3)))
    (a.map (leftEmb ρ δ))
    ((glCopies _ (B⁻¹)).val * b.map ρ * (glCopies _ B).val)

def GateTerminal (b : Gate S ι J) (δ σ : GK K) : Prop :=
  ∃ (I : Type) (u : Finset I) (c : I → ℂ) (q : I → ι → ℤ),
    (∀ i ∈ u, ∀ j, 0 ≤ q i j ∧ q i j ≤ band S) ∧
    Near (allowance S ι J r) (-((S.s : ℝ) ^ (S.B + 12)))
      (b.map (rightEmb σ))
      (∑ i ∈ u, c i • primal S (X.passMod ℓ S.level δ σ) t X.right (q i))

def GateService (E : Set (GK K)) : Prop :=
  ∀ q, ‖ivec ℂ q‖ ≤ S.M →
    ∃ a, GateRef S X t r a q ∧
      ∀ δ ∈ E, ∃ b, GateBridge S ρ B r a b δ ∧
        ∀ σ ∈ E, GateTerminal S X t r b δ σ

end

include ht

lemma works_of_gateService {r ε}
    (h : S.B + 16 ≤ S.L)
    (hε : r + Fintype.card ι * (3 / S.s : ℝ) ≤ ε)
    {E : Set (GK K)}
    (F : IntermediateField ℚ ℂ)
    (hF : ∀ σ : GK K, (σ : GQ) ∈ GK F → σ ∈ E)
    (hs : GateService S X ρ t (v.gauge S.deg) r E) :
    Works ρ S (extract (ι := ι)) weight 1 (cap ι) (S.L * Fintype.card ι) v ε F := by
  have hr : r ≤ ε := le_trans (le_add_of_nonneg_right (by positivity)) hε
  have hr' : allowance S ι (Mon Y S.deg) r ≤ ε * Fintype.card (S.State (Sheet S ι) Y) :=
    mul_le_mul_of_nonneg_right hr (by positivity)
  choose a ha hbridge using fun i => hs _ (step_norm S i)
  refine ⟨Sheet S ι, Cmd ι, inferInstance, inferInstance, inferInstance, inferInstance,
    panel S, valid S, excites X S, a, ⟨fun i => (ha i).1, fun i => ?_⟩, ?_⟩
  · rw [← primal_ref S v ht]
    exact (ha i).2.mono hr' le_rfl
  intro δ hδ
  choose b hb hterm using fun i => hbridge i δ (hF δ hδ)
  refine ⟨b, ⟨fun i => (hb i).1, fun i => (hb i).2.mono hr' le_rfl⟩, ?_⟩
  intro σ hσ
  let G := X.passMod ℓ S.level δ σ
  refine ⟨tile S G, tile_box S G, fun i => ?_⟩
  obtain ⟨I,u,c,q,hq,hn⟩ := hterm i σ (hF σ hσ)
  obtain ⟨Z,hz,he⟩ := primal_terminal S G v ht h u c q hq
  refine ⟨Z, by rwa [auxPair_passMod], (hn.trans_lowRank he).mono ?_ le_rfl⟩
  exact (add_mul ..).symm.trans_le (mul_le_mul_of_nonneg_right hε (by positivity))

end OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive
