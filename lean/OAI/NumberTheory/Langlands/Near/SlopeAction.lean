module

public import OAI.NumberTheory.Langlands.Near.Face
public import OAI.NumberTheory.Langlands.Tilt.GaloisTilt
import OAI.NumberTheory.Langlands.Near.Tow

/-!
# Rotation and Galois translation on flat samples
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands.FF NearDisc

variable {p : ℕ} [Fact p.Prime]

def soil (m : ℕ) : Snow p →*₀ D p where
  toFun := (summit p).root m
  map_zero' := Subtype.ext (map_zero (melt m))
  map_one' := Subtype.ext (map_one (melt m))
  map_mul' x y := Subtype.ext (map_mul (melt m) x y)

lemma soil_surj (m : ℕ) : Function.Surjective (soil (p:=p) m) := (summit p).surj m

def veil (g : Gp p) (x : Snow p) : Snow p :=
  ⟨g • x.val, by rw [mem_unitBall,Tilt.norm_smul_galois]; exact x.property⟩

lemma veil_one (x : Snow p) : veil 1 x = x :=
  Subtype.ext (one_smul _ x.val)

lemma veil_mul (g : Gp p) (x y : Snow p) : veil g (x*y) = veil g x * veil g y :=
  Subtype.ext (smul_mul' g x.val y.val)

lemma veil_inv (g : Gp p) (x : Snow p) : veil g⁻¹ (veil g x) = x :=
  Subtype.ext (inv_smul_smul g x.val)

lemma veil_zero (g : Gp p) : veil g 0 = 0 := Subtype.ext (smul_zero _)

lemma soil_veil (g : Gp p) (x : Snow p) (m) :
    soil m (veil g x) = g • soil m x := rfl

lemma Looping.soil {z : Snow p} (hz : Looping z) : soil 0 z = 1 := Subtype.ext hz

lemma Looping.veil {z : Snow p} (hz : Looping z) (g : Gp p) : Looping (veil g z) := by
  change g • melt 0 z = _
  rw [hz,smul_one]

lemma orbit {x y : Snow p} (e : soil 0 x = soil 0 y) : ∃ z, Looping z ∧ z*x = y := by
  have t : melt 0 x = melt 0 y := congrArg Subtype.val e
  have n : ‖x.val‖ = ‖y.val‖ := by
    change ‖x‖ = ‖y‖
    rw [← norm_melt,← norm_melt y,t]
  by_cases hx : x.val = 0
  · rw [hx,norm_zero] at n
    exact ⟨1,map_one (melt 0), by
      rw [one_mul]
      exact Subtype.ext (hx.trans (norm_eq_zero.mp n.symm).symm)⟩
  let z : Snow p := ⟨y.val / x.val, by
    rw [mem_unitBall,norm_div,← n,div_self (norm_ne_zero_iff.mpr hx)]⟩
  have r : z*x = y := Subtype.ext (div_mul_cancel₀ _ hx)
  refine ⟨z,?_,r⟩
  have h : 0 < ‖melt 0 x‖ := (norm_melt x).symm ▸ (show 0 < ‖x.val‖ from norm_pos_iff.mpr hx)
  refine mul_right_cancel₀ (norm_pos_iff.mp h) ?_
  rw [← map_mul,r,one_mul,t]

open Filter

lemma scalar_pass (g : Gp p) (z : Snow p) {a} (ha : a ∈ summitBase p) :
    twistRow g (fun t => z * veil g t) a ∈ summitBase p := by
  have h : ∀ᶠ i in atTop, a ∈ (summit p).step i := ha
  obtain ⟨i,b,hb,rfl⟩ := h.exists
  have m : Row.pull (fun x => soil i z * x) b ∈ analytic p := by
    apply analytic_pull _ _ hb
    exact (analytic p).smul_mem (coord_mem p) (melt i z)
  have w := (summit p).pull_mem i (analytic_twist g m)
  have e (t) : (summit p).root i (z * veil g t) = soil i z * g • soil i t :=
    (map_mul (soil i) ..).trans (by rw [soil_veil])
  convert w using 1
  exact Row.ext fun t => congrArg (fun s => g⁻¹ • b s) (e t)

namespace Twist

variable {n : ℕ} {G : Subgroup (Gp p)} {H : Type} [Group H] [TopologicalSpace H]
  (W : Twist G p n H)

def passage (g : G) (z : Snow p) (s : Snow p × H) : Snow p × H :=
  (z * veil g s.1, W.ride g (soil 0 s.1) s.2)

lemma passage_one (z : Snow p) (s : Snow p × H) :
    W.passage 1 z s = (z*s.1,s.2) := by simp [passage,veil_one]

lemma passage_inv (g : G) (s : Snow p × H) :
    W.passage g⁻¹ 1 (W.passage g 1 s) = s := by
  simp only [passage,one_mul,InvMemClass.coe_inv,veil_inv,soil_veil]
  change (s.1,W.ride g⁻¹ (g • _) _) = _
  rw [← W.ride_mul,inv_mul_cancel,W.ride_one]

def rudder (g : G) (k : H) : H := W.ride g 0 k

lemma rudder_eq (g : G) (k : H) :
    W.rho (W.rudder g k) = W.c g 0 * W.rho k * (W.c g 0)⁻¹ :=
  W.ride_eq ..

lemma steer (g : G) (z : Snow p) (k : H) (s : Snow p × H) :
    W.passage g z (s.1,s.2*k) = ((W.passage g z s).1, (W.passage g z s).2 * W.rudder g k) := by
  simp only [passage]
  refine Prod.ext rfl (W.inj ?_)
  dsimp only
  simp [W.rudder_eq, W.ride_eq,mul_assoc]

variable [IsTopologicalGroup H] [CompactSpace H]

def trail : Trail p n H where
  S := (summit p).top W.S
  mat := (Units.coeHom _).comp W.rho
  cont := W.cont

omit [IsTopologicalGroup H] in
lemma continuous_rudder (g : G) : Continuous (W.rudder g) := by
  apply (W.cont.isClosedEmbedding
    (Units.val_injective.comp W.inj)).isInducing.continuous_iff.mpr
  simp only [Function.comp_def,rudder_eq,Units.val_mul]
  exact (continuous_const.mul W.cont).mul continuous_const

private lemma pass_top :
    W.trail.S = W.S.pull (R':=summitBase p) ((summit p).root 0) ((summit p).pull_mem 0) := rfl

private lemma pass_ind (ρ : Column (Snow p) H (Cp p) →+* Column (Snow p) H (Cp p))
    (low : ∀ b ∈ W.S.A, ρ (changeBase ((summit p).root 0) b) ∈ W.trail.S.A)
    (constant : ∀ a ∈ summitBase p, ρ (base a) ∈ W.trail.S.A)
    {f} (m : f ∈ W.trail.S.A) :
    ρ f ∈ W.trail.S.A := by
  rw [pass_top] at m
  refine W.S.pull_induction (R':=summitBase p) ((summit p).root 0) ((summit p).pull_mem 0)
    (P:=fun x => ρ x ∈ W.trail.S.A) m low constant ?_ ?_
  · intro _ _ s t; rw [map_mul]; exact mul_mem s t
  · intro _ _ s t; rw [map_add]; exact add_mem s t

lemma pass (g : G) {z} (hz : Looping z) {f} (m : f ∈ W.trail.S.A) :
    twistRow g (W.passage g z) f ∈ W.trail.S.A := by
  refine W.pass_ind _ ?_ ?_ m
  · intro b hb
    have eq : twistRow g (W.passage g z) (changeBase ((summit p).root 0) b) =
        changeBase ((summit p).root 0) (twistRow g (W.act g) b) := by
      refine Row.ext fun t => ?_
      change (g.val)⁻¹ • b (soil 0 (z * veil g _),_) = _
      rw [map_mul,hz.soil,one_mul,soil_veil]
      rfl
    rw [eq]
    rw [pass_top]
    have bv : twistRow g (W.act g) b ∈ W.S.A := W.stable g hb
    exact W.S.mem_pull (R':=summitBase p) ((summit p).root 0) ((summit p).pull_mem 0) bv
  · intro a ha
    have eq : twistRow g (W.passage g z) (base a) =
        base (H:=H) (twistRow g (fun t => z * veil g t) a) := Row.ext fun _ => rfl
    rw [eq]
    exact W.trail.S.lift (scalar_pass g.val z ha)

lemma route (g : G) (U : Levels H) :
    ∃ V : Levels H, ∀ k ∈ V, W.rudder g k ∈ U :=
  W.trail.S.tiny 0 ((W.continuous_rudder g).continuousAt.eventually
    (U.isOpen.mem_nhds (show W.rudder g 1 ∈ U by
      rw [rudder,W.ride_origin]
      exact U.one_mem)))

lemma slice_pass (g : G) {z} (hz : Looping z) {U V : Levels H}
    (e : ∀ k ∈ V, W.rudder g k ∈ U) {f} (m : f ∈ W.trail.S.slice U) :
    twistRow g (W.passage g z) f ∈ W.trail.S.slice V := by
  refine without_expected_type W.trail.S.slice_ind m ((W.trail.S.closed_slice V).preimage
    (show Continuous (twistRow g.val (W.passage g z)) from Row.continuous_act ..)) ?_
  intro b d l
  refine W.trail.S.slice_mem (W.pass g hz d) (fun k hk => Row.ext fun s => ?_)
  change g.val⁻¹ • b (W.passage g z (s.1,s.2*k)) = g.val⁻¹ • b (W.passage g z s)
  rw [steer]
  exact congrArg (g.val⁻¹ • ·) (DFunLike.congr_fun (l _ (e k hk)) _)

variable [Theory] {I : Region} [I.IsBounded]

lemma clean {f : Face p I I} (g : G) (a : ∀ x, f.map (ice I x) = ice I (veil g.val⁻¹ x))
    {z} (hz : Looping z) :
    f.Clean (W.passage g z) W.trail.S := by
  intro U x hx
  obtain ⟨V,e⟩ := W.route g U
  exact ⟨V,fun s => veil g.val⁻¹ (x (W.passage g z s)),
    fun n => W.slice_pass g hz e (hx n),fun _ => a _⟩

lemma spins : W.trail.Spins I := by
  let f : Face p I I := ⟨AlgHom.id _ _, fun _ => le_rfl⟩
  intro z hz u v X b
  have c : f.Clean (fun s => (z*s.1,s.2)) W.trail.S := by
    rw [← funext (W.passage_one z)]
    refine W.clean 1 (fun x => ?_) hz
    change _ = ice I (veil 1⁻¹ x)
    rw [inv_one,veil_one]; rfl
  exact c.band (fun _ _ => rfl) b

end Twist
end OAI.NumberTheory.Langlands.Near
