module

public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Stability
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Measurement
public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Steps

/-!
# Measurements along convergent families of sites

Prove compatibility with reflections and monodromy, interpolation along disks,
and the existence of simultaneous representatives.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
open Holonomy PathTransport MovingFlags Growth Matrix Filter Topology
open scoped Alphabet PathTransport.Speed

variable {P : Pole} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev PairBit (d : ℕ) (ι : Type) (b : ℕ) :=
  ComplexDigits b (Ix d ι) × ComplexDigits b (Ix d ι)

def cableAdd (b : ℕ) (u v : Ix d ι → ℤ) :
    PairBit d ι b ≃+ PairBit d ι b where
  toEquiv := cableBase b u v
  map_add' x y := Prod.ext (by simp [cableBase_apply, sub_add_sub_comm]) rfl

variable (d ι) in
def mirrorAdd (b : ℕ) :
    PairBit d ι b ≃+ PairBit d ι b :=
  (AddEquiv.neg _).prodCongr (.refl _)

variable (d) in
def hitAdd (b : ℕ) (j : ι) (g : Holonomy.Loop P) :
    ComplexDigits b (Ix d ι) ≃+ ComplexDigits b (Ix d ι) where
  toEquiv := hitBase d b j g
  map_add' x y := by simp [hitBase_apply]

variable (d) in
def pairAdd (b : ℕ) (j : ι) (g : Holonomy.Loop P) :
    PairBit d ι b ≃+ PairBit d ι b :=
  (AddEquiv.refl _).prodCongr (hitAdd d b j g)

variable [StateSpace.Facts] {I : Type} {B : ScaledFamily I} {K S : LogScale B.U} {N R : ℕ} {η : ℝ}
variable (F : Measurement B K S N R η)

variable (d) in
def body (t : I → Holonomy.Site P ι) : Register B (screen K R) (Ix d ι) :=
  F.x (day _ d t)

variable (d ι) in
def hood : Register B (screen K R) (Ix d ι) :=
  F.x (paired (fun _ => 0) 1)

variable (d) in
def cloth (t : I → Holonomy.Site P ι) : LimitState B (fun i => PairBit d ι (screen K R i)) :=
  (hood d ι F).pack (body d F t)

lemma hood_step :
    hood d ι F = Register.step B (screen K R) (Ix d ι) (fun i => WeightCut.radius R (K.height i)) :=
  F.lamp _

omit [StateSpace.Facts] in
private lemma trivial_tame (h : IntermediateScale K S) :
    (paired (fun _ : Ix d ι => 0) 1).ScaledTame K.tall S N :=
  paired_tame h (fun _ => Nat.zero_le _) (by
    rw [WeightScale.dress, mul_one, inv_mul_cancel]
    exact .one)

lemma hood_band : (hood d ι F).Band 0 1 :=
  F.bandDial (trivial_tame F.midscale)

variable (size : ∀ j : Ix d ι, deg j ≤ N)
variable {t s : I → Holonomy.Site P ι}

include size

lemma body_length (h : ControlledProfile K d t) :
    (body d F t).length = algebraMap ℝ _ (2 * ((R : ℝ) * Fintype.card (Ix d ι))) := by
  rw [body, F.lengthDial (h.tame F.midscale size), day, paired_degreeSum, add_zero]

lemma bodyDisc {k : I → ℂ → Holonomy.Site P ι} (safe : BoundedDisks K d k) :
    Disc (fun z => body d F (fun i => k i (z i))) :=
  F.disc (lit F.midscale size safe.disk safe.calm)

lemma body_stable {r} (ht : Tendsto t B.U (𝓝 r)) (hs : Tendsto s B.U (𝓝 r))
    (shy : RapidlyClose K t s) :
    body d F t = body d F s :=
  LimitState.eq_of_length_le
    (F.leDial ((calm ht).tame F.midscale size) ((calm hs).tame F.midscale size)
      (stable_arrow F.midscale ht hs shy))
    (by rw [body_length F size (calm ht), body_length F size (calm hs)])

lemma relabel_cable (h : ControlledProfile K d t) (u v : Ix d ι → ℤ)
    (green : ∀ᶠ i in B.U, Green v (t i)) :
    (cloth d F t).relabel (fun i => (cableAdd (screen K R i) u v).toEquiv) = cloth d F t := by
  have a : LimitState.Map (fun i => ComplexDigits.iAct (screen K R i) (vecMulVec u v)) (body d F t) (hood d ι F) :=
    (F.arrowDial (trivial_tame F.midscale) (h.tame F.midscale size)
      ((cable_arrow u v green).dial _)).congr (fun i p => by rw [transpose_vecMulVec])
  refine LimitState.relabel_eq_of_length (.addEquiv _) ?_ le_rfl
  have b := LimitState.map_snd (hood d ι F) (body d F t)
  exact ((LimitState.map_fst _ _).sub (a.comp b)).pair b

omit size in
lemma relabel_mirror :
    (cloth d F t).relabel (fun i => (mirrorAdd d ι (screen K R i)).toEquiv) = cloth d F t :=
  LimitState.relabel_eq_of_length (.addEquiv _)
    ((LimitState.map_neg_self (hood d ι F)).prod (LimitState.map_self (body d F t))) le_rfl

lemma relabel_pairAdd (ht : ControlledProfile K d t) (hs : ControlledProfile K d s) (j : ι) (g : I → Holonomy.Loop P)
    (tw : ∀ᶠ i in B.U, s i = (t i).twist (hit j (g i))) :
    (cloth d F t).relabel (fun i => (pairAdd d (screen K R i) j (g i)).toEquiv) =
      cloth d F s := by
  refine LimitState.relabel_eq_of_length (.addEquiv _) ?_ ?_
  · exact (LimitState.map_self (hood d ι F)).prod
      (F.arrowDial (hs.tame F.midscale size) (ht.tame F.midscale size)
        (mono_arrow F.midscale ht hs tw))
  · rw [cloth,cloth,LimitState.length_pack,LimitState.length_pack,body_length F size ht,body_length F size hs]

/-- Simultaneous pointwise representatives near a fixed site. Use a disk
sweeping a fine net and stability. -/
theorem body_near (r : Holonomy.Site P ι) :
    ∃ x : ∀ i, Holonomy.Site P ι → B.arena i (ComplexDigits (screen K R i) (Ix d ι)),
      (∀ i t, StateSpace.Caps 0 1 (x i t)) ∧
      ∀ t : I → Holonomy.Site P ι, Tendsto t B.U (𝓝 r) →
        StateFamily.Represents (fun i => x i (t i)) (body d F t) := by
  obtain ⟨g,a,safe,net⟩ := safe_wander K d r
  obtain ⟨x,_,c,represents⟩ := bodyDisc F size safe
  refine ⟨fun i t => x i (a i t), fun i t => c i _ (by simp), fun t ht => ?_⟩
  obtain ⟨ht',shy⟩ := net t ht
  rw [← body_stable F size ht' ht shy]
  exact represents (Growth.rim fun i => a i (t i))

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
