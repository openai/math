module

public import OAI.NumberTheory.Langlands.MGL.Mir.CoeffFacts
public import OAI.NumberTheory.Langlands.MGL.Mir.Stage

/-!
# Partial Whittaker coefficients

The period `Phi` at stage k+1 is the character period on the radical of
shape (k+1,1,…,1). Its last column coefficient is the period at stage k.
Its zero column coefficient is a partially untwisted period on that same
radical of shape (k,1,…,1), hence vanishes for cusp forms.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.MGL.Mir

open MeasureTheory.Langlands

open _root_.MeasureTheory

variable {F : Type} [Field F] [NumberField F] {n k : ℕ}

local notation "G" => MGL n (Adele F)
local notation "N" => unip n (Adele F)
local notation "R" => MonoidHom.range (rat : MGL n F →* G)
local notation "Ψ" => AddCharacter (Adele F)

def Phi (h : k ≤ n) (ψ : Ψ) (f : G → ℂ) (g : G) : ℂ :=
  period (front h) (fun u => f (u*g) * twist ψ u)

def colHom (h : k+1 ≤ n) : Vec k F →* G where
  toFun x := col h x.val
  map_one' := col_zero _
  map_mul' _ _ := col_add _ _ _

variable [HaveUnipotentDHaar F]

theorem vec_period (k : ℕ) : ∃ μ : Measure (Vec k F), IsPeriod vecRat μ := by
  let s := front k.le_succ
  let U := s.unipotent (Adele F)
  let i : Vec k F →* U := (colHom le_rfl).codRestrict _ (fun _ => col_mem le_rfl _)
  let j (u : U) := Vec.mk (lastCol u.val)
  have ji (x) : j (i x) = x := by
    apply Vec.ext
    change lastCol (col le_rfl x.val) = _
    rw [col,embedUL_refl,lastCol_column]
  have hi : Function.Surjective i := by
    intro u
    obtain ⟨v,hv,x,hx⟩ := V_split (k := k) le_rfl u.2
    rw [V_top hv, one_mul] at hx
    exact ⟨Vec.mk x,Subtype.ext hx⟩
  let p : U →* Vec k F := {
    toFun := j
    map_one' := by simpa only [map_one] using ji 1
    map_mul' a b := by
      obtain ⟨x,rfl⟩ := hi a
      obtain ⟨y,rfl⟩ := hi b
      rw [← map_mul,ji,ji,ji] }
  refine ⟨_,(lat_period s F).map p
    (Vec.continuous_mk.comp (continuous_lastCol.comp continuous_subtype_val))
    (fun x => ⟨i x,ji x⟩) ?_⟩
  intro u hu
  change u.val ∈ rat.range at hu
  obtain ⟨γ,hγ⟩ := hu
  refine ⟨lastCol γ, Vec.ext ?_⟩
  change vec (lastCol γ) = lastCol u.val
  rw [← hγ]
  rfl

variable {ψ : AddCharacter (Adele F)} {f : MGL n (Adele F) → ℂ}

theorem Phi_one (h : 1 ≤ n) (hψ : ψ.IsGlobal) (hf : NForm f) :
    Phi h ψ f = whittakerCoeff ψ f :=
  funext (fun g => period_eq _ (Blocks.ones n) ((hf.right g).mul (twist_test hψ)) (V_one h))

theorem Phi_top (ψ : Ψ) (f : G → ℂ) : Phi (le_refl n) ψ f = f := by
  funext g
  apply period_const
  intro u hu
  rw [V_top hu,one_mul,twist_one,mul_one]

section

variable (h : k+1 ≤ n)

theorem Phi_inv (hψ : ψ.IsGlobal) (hc : Continuous f)
    (hr : ∀ γ g, f (rat γ * g) = f g)
    (a : MGL (k+1) F) (ha : a ∈ mirab (k+1) F) (g : G) :
    Phi h ψ f (rat (embedUL h a) * g) = Phi h ψ f g := by
  let b := rat (embedUL h a)
  let e := MulAut.conj b
  have be : b = embedUL h (rat a) := rat_emb h a
  have he (x : G) : e x ∈ V h (Adele F) ↔ x ∈ V h (Adele F) := by
    change b*x*b⁻¹ ∈ _ ↔ _
    rw [be]
    constructor
    · intro hx
      simpa [mul_assoc] using conj_embed h (rat a)⁻¹ hx
    · exact conj_embed h (rat a)
  have er (x) (hx : x ∈ R) : e x ∈ R := by
    have hb : b ∈ R := ⟨_,rfl⟩
    exact (R).mul_mem ((R).mul_mem hb hx) ((R).inv_mem hb)
  refine (period_change (front h) (front h)
    (((NForm.full hc hr).right (b*g)).mul (twist_test hψ))
    e ((continuous_const.mul continuous_id).mul continuous_const) he er).trans ?_
  apply period_congr
  intro u hu
  have es : simpleSum (e u) = simpleSum u := by
    change simpleSum (b*u*b⁻¹) = _
    rw [be]
    exact simpleSum_conj h (map_mem_mirab _ ha) hu
  have bx : e u * (b*g) = b * (u*g) := by simp [e,mul_assoc]
  rw [bx, twist,es]
  exact congrArg (· * twist ψ u) (hr _ _)

theorem Phi_stage (hψ : ψ.IsGlobal) (hc : Continuous f)
    (hr : ∀ γ g, f (rat γ * g) = f g) :
    Stage h (Phi h ψ f) := by
  refine ⟨twist_cont _ (NForm.full hc hr) (continuous_twist ψ) (norm_twist ψ), ?_, ?_⟩
  · intro a g
    rw [← embedUL_embedUL k.le_succ a h]
    exact Phi_inv h hψ hc hr _
      (embedUL_mem_mirab _ _ (Nat.lt_succ_self k)) g
  · intro v g
    rw [← rat_col]
    exact Phi_inv h hψ hc hr _
      (unip_le_mirab (column_mem_unip v)) g

variable {μ : Measure (Vec k F)}

theorem proj_Phi (hf : NForm f) (hμ : IsPeriod vecRat μ)
    (ψ : Ψ) (a : Fin k → F) {ω : G → ℂ} (hω : PeriodTest ω)
    (hm : ∀ v ∈ V h (Adele F), ∀ x : Vec k F,
      ω (v * col h x.val) = twist ψ v * (char ψ a x)⁻¹)
    (g : G) :
    proj h μ ψ a (Phi h ψ f) g =
      period (front (pre h)) (fun u => f (u*g) * ω u) := by
  symm
  have ratCol : ∀ x ∈ vecRat, colHom h x ∈ R := by
    rintro _ ⟨b,rfl⟩
    exact ⟨_,rat_col h b⟩
  have hs : ∀ u ∈ V (pre h) (Adele F), ∃ v ∈ V h (Adele F), ∃ x,
      v * colHom h x = u := by
    intro u hu
    obtain ⟨v,hv,x,e⟩ := V_split h hu
    exact ⟨v,hv,Vec.mk x,e⟩
  refine (period_chain _ _ (V_le h) hμ (colHom h)
    ((col_continuous h).comp Vec.continuous_val) (fun x => col_mem h x.val)
    ratCol hs ((hf.right g).mul hω)).trans ?_
  unfold proj coeff
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  unfold slice Phi
  apply period_factor
  intro v hv
  change f (v * col h x.val * g) * ω (v * col h x.val) = _
  rw [hm v hv x,mul_assoc,mul_assoc]

theorem Phi_last (hψ : ψ.IsGlobal) (hf : NForm f) (hμ : IsPeriod vecRat μ) :
    proj h μ ψ (eLast k F) (Phi h ψ f) = Phi (pre h) ψ f := by
  funext g
  refine proj_Phi h hf hμ ψ _ (twist_test hψ) ?_ g
  intro v hv x
  rw [twist_mul ψ (le_unip h hv) (col_mem_unip h _)]
  simp only [twist,simpleSum_col,eLast_vec,char]

end

/-! ## The constant coefficient -/

def tailTwist (ψ : Ψ) (j : ℕ) (u : G) : ℂ := (ψ (late j u) : ℂ)⁻¹

omit [HaveUnipotentDHaar F] in
theorem tail_mul (ψ : Ψ) (j) {u v : G} (hu : u ∈ N) (hv : v ∈ N) :
    tailTwist ψ j (u*v) = tailTwist ψ j u * tailTwist ψ j v := by
  simp [tailTwist, late_mul hu hv,mul_comm]

omit [HaveUnipotentDHaar F] in
theorem tail_test (hψ : ψ.IsGlobal) (j) : PeriodTest (tailTwist (n := n) ψ j) := by
  constructor
  · unfold tailTwist
    have := late_continuous (n := n) («R» := Adele F) j
    exact Continuous.inv₀ (by fun_prop) (fun _ => Circle.coe_ne_zero _)
  · rintro _ hγ ⟨γ,rfl⟩ u hu
    rw [tail_mul ψ j hγ hu,tailTwist]
    have e : late j (rat γ) = algebraMap F (Adele F) (late j γ) := late_map _ _ _
    rw [e,hψ.2,Circle.coe_one,inv_one,one_mul]

theorem Phi_zero (h : k+1 ≤ n) (hk : 0 < k) (hψ : ψ.IsGlobal)
    (hf : NForm f) (hu : IsCuspidal f) {μ : Measure (Vec k F)}
    (hμ : IsPeriod vecRat μ) :
    proj h μ ψ 0 (Phi h ψ f) = 0 := by
  funext g
  refine (proj_Phi h hf hμ ψ 0 (tail_test hψ (k+1)) ?_ g).trans ?_
  · intro v hv x
    rw [tail_mul ψ _ (le_unip h hv) (col_mem_unip h _),char_zero]
    simp [tailTwist, late_V h hv, late_col, twist]
  · refine period_zero _ _ (two_le_V (pre h)) ((hf.right g).mul (tail_test hψ (k+1))) ?_
    intro u hmem
    let s := two (pre h)
    have hz : period s (fun v => f (v * (u*g))) = 0 :=
      hu _ _ _ hk (by omega) (u*g)
    refine (period_factor s (g := fun v => f (v * (u*g))) (tailTwist ψ (k+1) u) ?_).trans ?_
    · intro v hv
      rw [tail_mul ψ _ (s.unipotent_le_unip hv) (le_unip (pre h) hmem)]
      simp [tailTwist,late_two (pre h) hv,mul_assoc]
    · rw [hz,zero_mul]

end OAI.NumberTheory.Langlands.MGL.Mir
