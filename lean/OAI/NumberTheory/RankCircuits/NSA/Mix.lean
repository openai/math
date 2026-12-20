/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.NSA.MeasureOps
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

/-!
# Discrete mixtures

Shorthand for a measure with moderate mass and slim support.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

open Growth

namespace HMeasure

variable {G : Scale} {I J : Obj.{0}}

instance : G.Light (supp (0 : HMeasure I)) := by rw [supp_zero]; infer_instance

instance (i : I) : G.Light (supp (dirac i)) := by rw [supp_dirac]; infer_instance

instance (μ ν : HMeasure I) [G.Light (supp μ)] [G.Light (supp ν)] : G.Light (supp (μ+ν)) := by
  rw [supp_add]
  infer_instance

instance (a : ℝˢ) (μ : HMeasure I) [G.Light (supp μ)] : G.Light (supp (scale a μ)) :=
  Scale.light_of_subset (supp_scale a μ)

theorem light_sum [G.Small J] [HFinite J] {μ : J → HMeasure I} [∀ j, G.Light (supp (μ j))]
    (h : Legal μ) : G.Light (supp (sum μ)) := by
  obtain ⟨u,rfl⟩ := h.internal
  let B := opack (fun j => SupportObj (u j))
  have eB : ∀ j, ieval B j = SupportObj (u j) := by unfold B; standardize; exact fun _ => rfl
  have : ∀ j, G.Small (ieval B j) := fun j => by rw [eB]; exact G.light_small _
  have b := G.small_mod (ISigma B)
  have e : ∀ i ∈ supp (sum u), ∃ j, i ∈ supp (u j) :=
    fun i => (supp_sum (μ:=u) (by legal)).mp
  have x : (HFinset.card (supp (sum u)) : ℝˢ) ≤ hcard (ISigma B) := by
    unfold B
    standardize with e
    -- compare by injection
    apply Nat.cast_le.mpr
    have size (s : Finset I) : s.card = Nat.card s := by simp
    rw [size]
    choose f hf using e
    apply Nat.card_le_card_of_injective
      (fun i => ⟨f i.val i.property,i.val,hf i.val i.property⟩)
    exact fun _ _ p => Subtype.ext (congrArg (fun v => v.2.val) p)
  constructor
  trop only [x,b]

end HMeasure

@[ext] structure Mix (G : Scale) (I : Obj.{0}) where
  raw : HMeasure I
  modest : G.Mod (HMeasure.mass raw)
  short : G.Light (HMeasure.supp raw)

attribute [instance] Mix.short

namespace Mix

variable {G : Scale} {I J : Obj.{0}}

instance slim (μ : Mix G I) : HMeasure.SlimSupport μ.raw :=
  ⟨by unfold HMeasure.SupportObj; infer_instance⟩

instance (μ : Mix G I) : G.ModMass μ.raw := ⟨μ.modest⟩

instance : Law (Mix G I) (internalSpace Dyn.{0}) := Law.pull raw

instance : AllLegal (Mix G I) := ⟨fun μ => show Legal μ.raw by legal⟩

@[legal] theorem legal_raw : Legal (raw : Mix G I → _) := legal_fun fun _ _ h => h

@[legal] theorem legal_mk : Legal (@mk G I) := by
  legal_intro K u hu h _h s _s
  exact hu

abbrev supp (μ : Mix G I) := HMeasure.supp μ.raw

abbrev eval (μ : Mix G I) (f : I → G.R) := reval μ.raw f

@[legal] theorem legal_eval : Legal (@eval G I) := by legal
@[legal] theorem legal_supp : Legal (@supp G I) := by legal

instance : Zero (Mix G I) := ⟨⟨0, by rw [HMeasure.mass_zero]; trop, inferInstance⟩⟩

instance : Add (Mix G I) :=
  ⟨fun μ ν => ⟨μ.raw + ν.raw, by rw [HMeasure.mass_add]; exact μ.modest.add ν.modest, inferInstance⟩⟩

@[legal] theorem legal_add : Legal (· + · : Mix G I → _ → _) := by legal

theorem zero_eval {f : I → G.R} (_hf : Legal f) : eval 0 f = 0 := by
  have e := reval_approx_on (0 : Mix G I).raw (f := f) (g := fun _ => 0)
    (by legal) (by
      change ∀ i ∈ HMeasure.supp (0 : HMeasure I), _
      rw [HMeasure.supp_zero]
      intro i hi
      exfalso
      standardize with hi; simp at hi)
  rw [heval_zero] at e
  unfold eval; rtrop only [e]

theorem add_eval (μ ν : Mix G I) {f : I → G.R} (hf : Legal f) :
    (μ + ν).eval f = μ.eval f + ν.eval f := by
  obtain ⟨a,h⟩ := hf.approxRes_on (μ+ν).raw
  have e := reval_approx_on (μ+ν).raw (by legal) h
  rw [show (μ+ν).raw = μ.raw + ν.raw from rfl,HMeasure.supp_add] at h
  have l := reval_approx_on μ.raw (by legal) (fun i hi => h i (by standardize with hi; simp [hi]))
  have r := reval_approx_on ν.raw (by legal) (fun i hi => h i (by standardize with hi; simp [hi]))
  have t : heval (μ+ν).raw a = heval μ.raw a + heval ν.raw a := by
    change heval (μ.raw + ν.raw) a = _
    standardize; rfl
  unfold eval; rtrop only [e,l,r,t]

/-- Scaling by nonnegative part of a moderate coefficient. -/
def scale (c : ℝˢ) (μ : Mix G I) (mc : G.Mod c) : Mix G I :=
  ⟨HMeasure.scale c μ.raw, by rw [HMeasure.mass_scale]; trop [μ.modest], inferInstance⟩

@[legal] theorem legal_scale : Legal (@scale G I) := by unfold scale; legal

theorem scale_eval (c : ℝˢ) (μ : Mix G I) (mc) {f : I → G.R} (hf : Legal f) :
    (scale c μ mc).eval f = max (G.res c) 0 * μ.eval f := by
  obtain ⟨a,h⟩ := hf.approxRes_on μ.raw
  have e := reval_approx_on μ.raw (by legal) h
  have t := reval_approx_on (scale c μ mc).raw (by legal)
    (fun i hi => h i (HMeasure.supp_scale c μ.raw hi))
  unfold eval
  rw [← G.res_zero,← Scale.res_max mc G.mod_zero, ← Scale.res_eq e,
    ← Scale.res_mul (mc.max G.mod_zero) (by rtrop only [e]),← Scale.res_eq t]
  congr 1
  change heval (HMeasure.scale c μ.raw) a = _
  standardize; rfl

def atom (i : I) : Mix G I :=
  ⟨HMeasure.dirac i, by rw [HMeasure.mass_dirac]; trop, inferInstance⟩

@[legal] theorem legal_atom : Legal (@atom G I) := by unfold atom; legal

theorem atom_eval (i : I) {f : I → G.R} (hf : Legal f) :
    (atom i).eval f = f i := by
  have e := reval_congr (atom (G := G) i).raw hf (g := fun _ => f i) (by legal)
    (by change ∀ j ∈ HMeasure.supp (HMeasure.dirac i), _; simp)
  rw [reval_const, show HMeasure.mass (atom (G := G) i).raw = 1 from HMeasure.mass_dirac i,
    G.res_one,one_mul] at e
  exact e

variable [G.Small J]

def sum (μ : J → Mix G I) (h : Legal μ) : Mix G I :=
  letI := G.small_hFinite J
  ⟨HMeasure.sum (fun j => (μ j).raw), (modMass_bind (G := G) (HMeasure.count (HFinset.univ J))
    (ν := fun j => (μ j).raw) (by legal)).bound, HMeasure.light_sum (by legal)⟩

@[legal] theorem legal_sum : Legal (fun (m : J → Mix G I) h => sum m h) := by
  unfold sum; legal

theorem sum_eval (μ : J → Mix G I) (h) {f : I → G.R} (hf : Legal f) :
    (sum μ h).eval f = Scale.sum (fun j => (μ j).eval f) := by
  let := G.small_hFinite J
  obtain ⟨a,ha⟩ := hf.approxRes_on (sum μ h).raw
  have e := reval_approx_on (sum μ h).raw (by legal) ha
  have raw : Legal (fun j => (μ j).raw) := by legal
  have t := Scale.sum_approx (by legal) (fun j => reval_approx_on (μ j).raw (by legal)
    (fun i hi => ha i ((HMeasure.supp_sum raw).mpr ⟨j,hi⟩)))
  have k : heval (sum μ h).raw a = hsum (fun j => heval (μ j).raw a) := by
    change heval (HMeasure.sum fun j => (μ j).raw) a = _
    obtain ⟨b,hb⟩ := raw.internal
    simp only [congrFun hb]
    standardize; rfl
  unfold eval; rtrop only [e,t,k]

end Mix

namespace Mix

variable {G H : Scale} {I : Obj.{0}}

/-- Upgrade to larger scale. -/
def lift (le : G ≤ H) (μ : Mix G I) : Mix H I :=
  ⟨μ.raw, μ.modest.mono le, ⟨μ.short.bound.mono le⟩⟩

@[legal] theorem legal_lift (le : G ≤ H) : Legal (lift (I := I) le) := by
  unfold lift; legal

theorem lift_approx (le : G ≤ H) (μ : Mix G I) {f : I → G.R} {g : I → H.R}
    (hg : Legal g)
    (h : ∀ i ∈ μ.supp, (f i).val =ₐ[G.v] (g i).val) :
    (μ.eval f).val =ₐ[G.v] ((μ.lift le).eval g).val := by
  obtain ⟨a,ha⟩ := hg.approxRes_on μ.raw
  have lf : heval μ.raw a =ₐ[G.v] (μ.eval f).val :=
    reval_approx_on μ.raw (by legal) (fun i hi => by rtrop [ha i hi,h i hi])
  have lg : heval μ.raw a =ₐ[H.v] ((μ.lift le).eval g).val :=
    reval_approx_on (μ.lift le).raw (by legal) ha
  rtrop

@[simp] theorem zero_supp : (0 : Mix G I).supp = ∅ := HMeasure.supp_zero

theorem add_supp (μ ν : Mix G I) :
    (μ + ν).supp = μ.supp ∪ ν.supp := HMeasure.supp_add ..

theorem scale_supp (c) (μ : Mix G I) (mc) :
    (μ.scale c mc).supp ⊆ μ.supp := HMeasure.supp_scale ..

@[simp] theorem atom_supp (i : I) : (atom (G := G) i).supp = {i} := HMeasure.supp_dirac i

theorem sum_supp {J : Obj.{0}} [G.Small J] (μ : J → Mix G I) (h) {i : I} :
    i ∈ (sum μ h).supp ↔ ∃ j, i ∈ (μ j).supp := by
  have := G.small_hFinite J
  exact HMeasure.supp_sum (μ := fun j => (μ j).raw) (by legal)

end Mix
end OAI.NumberTheory.RankCircuits.NSA
