module

public import OAI.NumberTheory.Langlands.UnipPeriodAPI
public import OAI.MeasureTheory.Langlands.IsPeriod.PeriodChain
public import OAI.NumberTheory.Langlands.MGL.AdelicBasic
import OAI.NumberTheory.Langlands.ParabolicTop
import OAI.NumberTheory.Langlands.Decompose

/-!
# Periods over radicals

We will apply these identities nesting periods and twisting by characters.
For convenience apply them to functions on GL, required to be rational-periodic
on restriction to N.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.MGL.Mir

open MeasureTheory.Langlands
open _root_.MeasureTheory

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
variable {κ : Type} [Fintype κ] [LinearOrder κ] (t : Blocks n κ)

local notation "G" => MGL n (Adele F)
local notation "N" => unip n (Adele F)
local notation "U" => s.unipotent (Adele F)
local notation "V'" => t.unipotent (Adele F)
local notation "R" => MonoidHom.range (rat : MGL n F →* G)

def period (f : G → ℂ) : ℂ :=
  ∫ u : U, f u.val ∂(s.unipotentDHaar F)

structure PeriodTest (f : G → ℂ) : Prop where
  cont : Continuous f
  inv (γ : G) (hγ : γ ∈ N) (hγ' : γ ∈ R) (u : G) (hu : u ∈ N) :
    f (γ * u) = f u

/-- Continuous and invariant by N(F). -/
structure NForm (f : G → ℂ) : Prop where
  cont : Continuous f
  inv (γ : G) (hγ : γ ∈ N) (hγ' : γ ∈ R) (g) : f (γ * g) = f g

variable {f g : MGL n (Adele F) → ℂ}

theorem NForm.right (hf : NForm f) (x : G) : PeriodTest (fun u => f (u * x)) where
  cont := hf.cont.comp (continuous_id.mul continuous_const)
  inv γ hγ hγ' u _ := by rw [mul_assoc,hf.inv γ hγ hγ']

theorem NForm.full (hc : Continuous f) (hr : ∀ γ x, f (rat γ * x) = f x) :
    NForm f :=
  ⟨hc, by rintro _ _ ⟨γ,rfl⟩; exact hr γ⟩

theorem NForm.of_unip (hc : Continuous f)
    (hr : ∀ (γ : unip n F) x, f (rat γ.val * x) = f x) :
    NForm f := by
  refine ⟨hc, ?_⟩
  rintro _ hγ ⟨γ,rfl⟩
  have hγ' := ((Blocks.ones n).map_mem_unipotent_iff _
    (algebraMap F (Adele F)).injective _).mp hγ
  exact hr ⟨γ,hγ'⟩

theorem PeriodTest.mul (hf : PeriodTest f) (hg : PeriodTest g) :
    PeriodTest (fun u => f u * g u) where
  cont := hf.cont.mul hg.cont
  inv γ hγ hγ' u hu := by rw [hf.inv γ hγ hγ' u hu,hg.inv γ hγ hγ' u hu]

def lattice (F : Type) [Field F] [NumberField F] : Subgroup (s.unipotent (Adele F)) :=
  rat.range.comap (s.unipotent (Adele F)).subtype

theorem PeriodTest.contU (hf : PeriodTest f) : Continuous (fun u : U => f u.val) :=
  hf.cont.comp continuous_subtype_val

theorem PeriodTest.periodic (hf : PeriodTest f) :
    LeftPeriodic (lattice s F) (fun u : U => f u.val) :=
  fun γ hγ u => hf.inv _ (s.unipotent_le_unip γ.2) hγ _ (s.unipotent_le_unip u.2)

theorem period_congr (h : ∀ u ∈ U, f u = g u) : period s f = period s g :=
  integral_congr_ae (.of_forall fun u => h u.val u.property)

theorem period_factor (c : ℂ) (h : ∀ u ∈ U, f u = g u * c) :
    period s f = period s g * c :=
  (period_congr s (g := fun u => g u * c) h).trans (integral_mul_const c _)

local instance : SecondCountableTopology (s.unipotent (Adele F)) :=
  inferInstanceAs (SecondCountableTopology (s.unipotent (Adele F) : Set G))

variable [HaveUnipotentDHaar F]

theorem lat_period (F : Type) [Field F] [NumberField F] [HaveUnipotentDHaar F] :
    IsPeriod (lattice s F) (s.unipotentDHaar F) := by
  refine (s.isPeriod_unipotent F).mono ?_
  rintro _ ⟨u,rfl⟩
  exact ⟨u.val,rfl⟩

theorem period_const (c : ℂ) (h : ∀ u ∈ U, f u = c) : period s f = c := by
  have := (lat_period s F).prob
  rw [period_congr s (g := fun _ => c) h, period,integral_const,probReal_univ,one_smul]

theorem period_right (hf : PeriodTest f) (x) (hx : x ∈ U) :
    period s (fun u => f (u*x)) = period s f :=
  (lat_period s F).invariant (hf.contU s) (hf.periodic s) ⟨x,hx⟩

theorem period_change (hf : PeriodTest f)
    (e : G ≃* G) (he : Continuous e)
    (he' : ∀ x, e x ∈ U ↔ x ∈ V')
    (hr : ∀ x ∈ R, e x ∈ R) :
    period s f = period t (fun u => f (e u)) := by
  let i : V' →* U :=
    (e.toMonoidHom.comp (V').subtype).codRestrict _ (fun x => (he' x.1).mpr x.2)
  have hi : Continuous i := (he.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective i := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨⟨x,(he' x).mp hy⟩, rfl⟩
  exact (lat_period s F).of_surjective (lat_period t F) i hi hs
    (fun x hx => hr x.1 hx) (hf.contU s) (hf.periodic s)

theorem period_eq (hf : PeriodTest f) (he : U = V') : period s f = period t f :=
  period_change s t hf (.refl _) continuous_id
    (fun x => show x ∈ U ↔ x ∈ V' by rw [he]) (fun _ h => h)

theorem period_chain (h : V' ≤ U)
    {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    {Γ : Subgroup K} {μ : Measure K} (hμ : IsPeriod Γ μ)
    (j : K →* G) (hj : Continuous j) (hu : ∀ x, j x ∈ U)
    (hm : ∀ x ∈ Γ, j x ∈ R)
    (hs : ∀ u ∈ U, ∃ v ∈ V', ∃ x, v * j x = u)
    (hf : PeriodTest f) :
    period s f = ∫ x, period t (fun v => f (v * j x)) ∂μ := by
  let i := Subgroup.inclusion h
  have hc : IsClosed (i.range : Set (U)) := by
    have he : (i.range : Set (U)) = Subtype.val ⁻¹' (V' : Set G) := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩; exact y.2
      · exact fun hx => ⟨⟨x.1,hx⟩,rfl⟩
    rw [he]
    exact t.isClosed_unipotent.preimage continuous_subtype_val
  have hn : i.range.Normal := by
    constructor
    rintro _ ⟨y,rfl⟩ x
    have hx : x.val ∈ t.parabolic (Adele F) :=
      t.borel_le_parabolic (unip_le_borel (s.unipotent_le_unip x.2))
    exact ⟨⟨_,t.conj_mem_unipotent hx y.2⟩,rfl⟩
  refine (lat_period s F).chain (lat_period t F) hμ i (j.codRestrict _ hu)
    (continuous_subtype_val.subtype_mk _) (hj.subtype_mk _)
    (fun _ hx => hx) (fun x hx => hm x hx)
    hc hn ?_ (hf.contU s) (hf.periodic s)
  intro u
  obtain ⟨v,hv,x,e⟩ := hs u.1 u.2
  exact ⟨⟨v,hv⟩,x,Subtype.ext e⟩

theorem period_zero (h : V' ≤ U) (hf : PeriodTest f)
    (hz : ∀ u ∈ U, period t (fun v => f (v * u)) = 0) : period s f = 0 := by
  refine (period_chain s t h (lat_period s F) (U).subtype continuous_subtype_val
    (fun x => x.2) (fun _ hx => hx)
    (fun u hu => ⟨1,one_mem _,⟨u,hu⟩,one_mul _⟩) hf).trans ?_
  exact period_const s 0 hz

/-! ## Continuity with a bounded twist -/

theorem twist_integrable (hf : NForm f) (x : G)
    {ω : G → ℂ} (hω : Continuous ω) (hn : ∀ u, ‖ω u‖ = 1) :
    Integrable (fun u : U => f (u.val * x) * ω u.val) (s.unipotentDHaar F) := by
  refine (lat_period s F).integrable_norm_periodic
    (((hf.right x).contU s).mul (hω.comp continuous_subtype_val)) ?_
  simpa only [norm_mul,hn,mul_one] using
    (show LeftPeriodic (lattice s F) (fun u : U => ‖f (u.val * x)‖)
      from fun γ hγ u => congrArg norm ((hf.right x).periodic s γ hγ u))

theorem twist_continuous {X : Type*} [TopologicalSpace X] {f : X → G → ℂ}
    (hc : Continuous (Function.uncurry f)) (hf : ∀ x, NForm (f x))
    {ω : G → ℂ} (hω : Continuous ω) (hn : ∀ u, ‖ω u‖ = 1) :
    Continuous (Function.uncurry (fun x g => period s (fun u => f x (u * g) * ω u))) := by
  apply (lat_period s F).continuous_dist_periodic
    (f := fun p : X × G => fun u : U => f p.1 (u.val * p.2) * ω u.val)
  · exact (hc.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_snd).mul (continuous_snd.comp continuous_fst)))).mul
      (hω.comp (continuous_subtype_val.comp continuous_snd))
  · exact fun p => twist_integrable s (hf p.1) p.2 hω hn
  · intro p q γ hγ u
    dsimp only
    have e (p : X × G) : f p.1 ((γ*u).val * p.2) = f p.1 (u.val * p.2) :=
      ((hf p.1).right p.2).periodic s γ hγ u
    simp only [dist_eq_norm, ← sub_mul,norm_mul,hn,e]

theorem twist_cont (hf : NForm f)
    {ω : G → ℂ} (hω : Continuous ω) (hn : ∀ u, ‖ω u‖ = 1) :
    Continuous (fun g => period s (fun u => f (u * g) * ω u)) :=
  (twist_continuous s (f := fun _ : Unit => f)
    (hf.cont.comp continuous_snd) (fun _ => hf) hω hn).comp
      ((continuous_const (y := ())).prodMk continuous_id)

end OAI.NumberTheory.Langlands.MGL.Mir
