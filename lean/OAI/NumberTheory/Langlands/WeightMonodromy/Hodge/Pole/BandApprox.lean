module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.DigitCycle
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.SailBound
import OAI.ArithmeticGeometry.Langlands.FF.B.WittMaps
import OAI.NumberTheory.Langlands.Tower.TiltOps

/-!
# Bounded Witt approximation on the band

Keep digits analytic in a moving parameter by presenting Laurent
families over the tilt algebra.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands

open FF Sen.CC _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {S : Set (Cp p)} {T : Tower (Cp p) S}

def atX (x : T.X) : T.tiltAlgebra →+* Flat p :=
  (Pi.evalRingHom _ x).comp T.tiltAlgebra.val.toRingHom

lemma digit_analytic {y : T.X → BVec p} (w : Laurent p T.tiltAlgebra)
    (h : ∀ x, (y x).toLaurent = Laurent.map (atX x) w) (j : ℤ) :
    T.TiltFn (fun x => (y x).digit j) := by
  let : PerfectRing T.tiltAlgebra p := by
    have hb := PerfectRing.bijective_frobenius (R := Flat p) (p := p)
    refine ⟨⟨fun u v he => Subtype.ext (funext fun x =>
      hb.1 (congrArg (atX x) he)), fun u => ?_⟩⟩
    choose g hg using fun x => hb.2 (u.val x)
    have ha : T.TiltFn g := by
      apply Tower.TiltFn.of_pow 1
      rw [pow_one]
      exact Tower.TiltFn.congr u.property (fun x => (hg x).symm)
    exact ⟨⟨g,ha⟩,Subtype.ext (funext hg)⟩
  let : AG.ZeroCast T.tiltAlgebra p := by
    constructor
    rw [← map_natCast (algebraMap (Flat p) T.tiltAlgebra), CharP.cast_eq_zero, map_zero]
  refine Tower.TiltFn.congr (w.digit j).property (fun x => ?_)
  rw [← Bounded.digit_toLaurent, h, Laurent.digit_map]
  rfl

variable [Theory] [WittData] {b : Band p}

def CloseBand (f : T.X → b.R) (d : ℝ) : Prop :=
  ∃ (y : T.X → BVec p) (w : Laurent p T.tiltAlgebra),
    (∀ x, (y x).toLaurent = Laurent.map (atX x) w) ∧
      ∀ x, Deep p (f x - onBand b (y x)) d

lemma approx_one (c : b.R) (d : ℝ) :
    ∃ y, Deep p (c - onBand b y) d := by
  obtain ⟨y,hy⟩ := (B.denseRange_ofBounded (fun h => h)).exists_dist_lt c (pRad_pos p d)
  rw [dist_eq_norm] at hy
  exact ⟨y,hy.le⟩

lemma close_const (c : b.R) (d : ℝ) :
    CloseBand (T := T) (fun _ => c) d := by
  obtain ⟨y,hy⟩ := approx_one c d
  refine ⟨fun _ => y, Laurent.map (algebraMap _ _) y.toLaurent,
    fun x => ?_, fun _ => hy⟩
  rw [← RingHom.comp_apply, ← Laurent.map_comp,
    show (atX x).comp (algebraMap (Flat p) _) = RingHom.id _ from RingHom.ext fun _ => rfl,
    Laurent.map_id, RingHom.id_apply]

variable (ψ : T.X → Twist p) (ha : ∀ a, T.TiltFn (fun x => (ψ x).f a))

include ha

lemma close_map (c : b.R) (d : ℝ) :
    CloseBand (fun x => (ψ x).map b.I c) d := by
  obtain ⟨y,hy⟩ := approx_one c d
  let i : Flat p →+* T.tiltAlgebra :=
    (RingHom.pi (fun x => (ψ x).f)).codRestrict T.tiltAlgebra ha
  refine ⟨fun x => Bounded.transport p one_pos (ψ x).f
    (fun a => by rw [Real.rpow_one]; exact ((ψ x).isom a).le) y,
    Laurent.map i y.toLaurent, fun x => ?_, fun x => ?_⟩
  · rw [← RingHom.comp_apply (Laurent.map (atX x)), ← Laurent.map_comp,
      Bounded.toLaurent_transport]
    rfl
  · have hh : Deep p ((ψ x).map b.I (c - onBand b y)) d :=
      hy.of_norm_le ((B.norm_le_iff ..).mpr fun s hs =>
        (B.gauss_map_le (hs := hs) ..).trans (B.gauss_le_norm _ hs))
    erw [map_sub, Twist.map, onBand, B.map_ofBounded] at hh
    exact hh

lemma close_band {f} (hf : f ∈ regular b) (d : ℝ) :
    CloseBand (fun x => f (ψ x)) d := by
  induction hf using Subring.closure_induction generalizing d with
  | mem f h =>
    rcases h with ⟨c,rfl⟩ | ⟨c,rfl⟩
    · exact close_const c _
    · exact close_map ψ ha c _
  | zero => exact close_const 0 _
  | one => exact close_const 1 _
  | add f g _ _ ih jh =>
    obtain ⟨y,u,h,he⟩ := ih d
    obtain ⟨z,v,k,ke⟩ := jh d
    refine ⟨fun x => y x + z x, u+v, fun x => ?_, fun x => ?_⟩
    · rw [map_add, h, k, map_add]
    · simp only [Pi.add_apply]
      rw [map_add, add_sub_add_comm]
      exact (he x).add (ke x)
  | neg f _ ih =>
    obtain ⟨y,u,h,he⟩ := ih d
    refine ⟨fun x => -y x, -u, fun x => ?_, fun x => ?_⟩
    · rw [map_neg, h, map_neg]
    · simp only [Pi.neg_apply]
      rw [map_neg, neg_sub_neg]
      exact (he x).symm
  | mul f g hf hg ih jh =>
    obtain ⟨A,hA⟩ := regular_bound hf
    obtain ⟨B,hB⟩ := regular_bound hg
    obtain ⟨y,u,h,he⟩ := ih (max (d-B) A)
    obtain ⟨z,v,k,ke⟩ := jh (d-A)
    refine ⟨fun x => y x * z x, u*v, fun x => ?_, fun x => ?_⟩
    · rw [map_mul, h, k, map_mul]
    · have hy := ((he x).mono (le_max_right ..)).symm.add (hA (ψ x))
      rw [sub_add_cancel] at hy
      simp only [Pi.mul_apply]
      rw [map_mul, ← sub_add_sub_cancel _ (onBand b (y x) * g (ψ x)),
        ← sub_mul, ← mul_sub]
      exact (((he x).mul (hB _)).mono (sub_le_iff_le_add.mp (le_max_left ..))).add
        ((hy.mul (ke x)).mono (by linarith))

public lemma band_approx {f} (hf : f ∈ regular b) (d : ℝ) :
    ∃ y : T.X → BVec p,
      (∀ j, T.TiltFn (fun x => (y x).digit j)) ∧
      ∀ x, Deep p (f (ψ x) - onBand b (y x)) d := by
  obtain ⟨y,w,h,h'⟩ := close_band ψ ha hf d
  exact ⟨y,digit_analytic w h,h'⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
