module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Blend
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Wave

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

open Pane
variable {K : Type} [Field K] [NumberField K]
  {ν : FinEmb K p} {J : ℤ} {P : WPrism ν J}
variable {ι : Type} [Fintype ι]

variable [Fintype α] {L : Type} [Fintype L]
open Classical

namespace Ray
variable (R : Ray P S) {h : ℝ}

/-- Coefficients of world projection. -/
def flare (w : World S p α) := R.imageTone w (fun a => Pi.single a (1 : ℤ))

lemma palette_ideal (fit : R.Fits h) {w : World S p α} {c} (hc : c ∈ R.palette h w)
    {x : α → P.R}
    (mem : ∑ a, (P.wmap w.M.A) (x a) * R.flare w a ∈ R.D.ideal.map (P.wmap w.M.A)) :
    ∑ a, c a * x a ∈ R.D.ideal :=
  hc _ (R.hear_of_proj fit mem)

lemma palette_plane (fit : R.Fits h) {w : World S p α} {c} (hc : c ∈ R.palette h w)
    {X : Plane P L} (hx : R.D.plinth L ≤ X) {x : α → L → P.T}
    (mem : ∑ a, R.flare w a • (P.overMap w.M.A ∘ x a) ∈ extend X w.M.A) :
    ∑ a, c a • x a ∈ X := by
  let b := RingOfIntegers.basis K
  have xf := (flat_le b).mpr hx
  rw [Pane.flat_plinth] at xf
  rw [← xray_flat b, ← R.D.dual_dual xf]
  intro r hr
  simp only [map_sum,map_smul,sum_dotProduct,smul_dotProduct,smul_eq_mul]
  refine R.palette_ideal fit hc ?_
  have := extended_dot b R.D mem hr
  simp only [map_sum,map_smul,xray_over,dotProduct_sum,dotProduct_smul, smul_eq_mul] at this
  convert! this using 2
  ext a
  simp [mul_comm,dotProduct]

/-- World fold -/
def overcast (w : World S p α) (x : α → P.T) :=
  ∑ a, R.flare w a • P.overMap w.M.A (x a)

/-- Blend fold -/
def undercast (c : α → P.R) (x : α → P.T) := P.ι (∑ a, c a • x a)

lemma of_wave (w : World S p α) (x : α → 𝓞 K) :
    R.overcast w (Over.ofR P.R ∘ x) = wave w R.E R.c x := by
  let b := RingOfIntegers.basis K
  refine Over.ext b (fun i => ?_)
  simp only [overcast,Function.comp_apply,oveR,map_sum,map_smul,Over.coord_ofR,
    smul_eq_mul,wave, AddMonoidHom.comp_apply,Model.coord_oe]
  refine Eq.trans ?_ (congrArg (w.M.wact.e R.E (R.E.slab R.c)) (w.coord_signal b i x).symm)
  change _ = w.proj R.E (R.E.slab R.c) (fun a => (b.repr (x a) i : Ainf p))
  rw [show (fun a => (b.repr (x a) i : Ainf p)) =
      ∑ a, b.repr (x a) i • (fun d => ((Pi.single d 1 : α → ℤ) a : Ainf p)) by
    funext; simp [Pi.single_apply]]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [map_zsmul,zsmul_eq_mul,mul_comm]
  rfl

omit [Fintype L] in
lemma of_blend (c : α → P.R) (x : α → L → 𝓞 K) (i : L) :
    undercast c (fun a => Over.ofR _ (x a i)) = P.blend c x i := by
  change _ = P.ι (P.ink c x i)
  rw [ink,Finset.sum_apply]; rfl

lemma hue_cast (fit : R.Fits h) {w : World S p α} {c} (hc : c ∈ R.palette h w)
    {x : α → P.T} {d : P.T} (div : P.overMap w.M.A d ∣ R.overcast w x) :
    undercast c x ∈ P.I d ⊔ P.crate R.D.k R.D.d := by
  let X := P.trace (lanes Unit (P.I d ⊔ P.crate R.D.k R.D.d))
  have lo : R.D.plinth Unit ≤ X := by
    rw [←P.trace_crate]
    exact Submodule.comap_mono (lanes_mono _ le_sup_right)
  let v : Unit → P.T := fun _ => d
  have vX : v ∈ X := mem_lanes.mpr fun _ =>
    Submodule.mem_sup_left (P.mem_I.mpr (P.atX_self d))
  have m : ∑ a, c a • (fun _ : Unit => x a) ∈ X := by
    refine R.palette_plane fit hc lo ?_
    obtain ⟨b,e⟩ := div
    convert! Submodule.smul_mem _ b (extend_of vX) using 1
    funext
    rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    exact e
  rw [show undercast c x = P.push (∑ a, c a • (fun _ : Unit => x a)) () by
    change _ = P.ι ((∑ a, c a • (fun _ : Unit => x a)) ())
    rw [Finset.sum_apply]; rfl]
  exact mem_lanes.mp m _

end Ray
end OAI.NumberTheory.RankCircuits.WPrism
