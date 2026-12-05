module
public import OAI.Yamabe.Manifolds.Bundle.Basic
public import OAI.Yamabe.Monopole.EquationPullbackDef
import OAI.Yamabe.Monopole.PrescriptionPullback
import OAI.Yamabe.Manifolds.Bundle.LocalAgreement
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Monopole.Background

namespace OAI

/-! # Transporting equations -/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe
open Monopole Manifolds Filter Set Topology

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type} [TopologicalSpace Y] [Space Y]
  {F : Type} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Z : Type} [TopologicalSpace Z] [Space Z]
  {H : Type} [Model Z H] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [RegularModel X ⊤] [RegularModel Y ⊤] [RegularModel Z ⊤]
variable {s : Set X} {f : X → Y} {t : Set Y} {x : X}

namespace Monopole.Equation

section Pull

variable {P Q : Bundle Y SO4} {q q' : Equation Y}

omit [RegularModel X ⊤] [RegularModel Y ⊤] in
theorem metric_pullW : (q.pullW f s).metric = Riemannian.pullWithin f s q.metric :=
  Solder.metric_pullWithin _ _ _

theorem pullW_id (hs : UniqueDiffOnLeaves s) (q : Equation X) : (q.pullW id s).AgreesOn q s :=
  ⟨fun _ hx => Connection.pullWithin_id hx hs q.solderForm, fun _ hx => Connection.pullWithin_id hx hs q.rotationConnection,
    fun _ _ => rfl⟩

theorem pullW_comp {g : Y → Z} (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hg : SmoothOn 1 g t) (hf : SmoothOn 1 f s) (hm : MapsTo f s t) (q : Equation Z) :
    (q.pullW (g ∘ f) s).AgreesOn ((q.pullW g t).pullW f s) s :=
  ⟨fun _ hx => Connection.pullWithin_comp hx hs ht (hg _ (hm hx)) (hf _ hx) hm q.solderForm,
   fun _ hx => Connection.pullWithin_comp hx hs ht (hg _ (hm hx)) (hf _ hx) hm q.rotationConnection,
   fun _ _ => rfl⟩

theorem pullW_frameW {a : Y → SO4} (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hf : SmoothOn 1 f s) (hm : MapsTo f s t) (ha : P.SmoothBundleMapOn Q 1 a t) (q : Equation Y) :
    ((q.frameW P Q a t).pullW f s).AgreesOn
      ((q.pullW f s).frameW (P.pull f) (Q.pull f) (a ∘ f) s) s :=
  ⟨fun _ _ => rfl,
   fun _ hx => (Bundle.gaugeWithin_pullWithin hx hs ht (hf _ hx) hm (ha _ (hm hx)) q.rotationConnection).symm,
   fun _ _ => rfl⟩

omit [RegularModel X ⊤] [RegularModel Y ⊤] in
theorem AgreesOn.pullW (h : q.AgreesOn q' t) (hm : MapsTo f s t) :
    (q.pullW f s).AgreesOn (q'.pullW f s) s :=
  ⟨fun _ hx => congrArg (fun a => a ∘L _) (h.theta (hm hx)),
   fun _ hx => congrArg (fun a => a ∘L _) (h.alpha (hm hx)),
   fun _ hx => h.prescription (hm hx)⟩

omit [RegularModel Y ⊤] in
theorem pullW_congr {g : X → Y} (hf : EqOn f g s) (q : Equation Y) :
    (q.pullW f s).AgreesOn (q.pullW g s) s := by
  constructor <;> intro x hx
  · simp only [pullW, Solder.pullWithin]
    rw [diffWithin_congr hx hf.eventuallyEq_nhdsWithin, hf hx]
  · simp only [pullW, Connection.pullWithin]
    rw [diffWithin_congr hx hf.eventuallyEq_nhdsWithin, hf hx]
  · exact congrArg q.prescription (hf hx)

theorem pullW_mono {r : Set X} (hr : UniqueDiffOnLeaves r) (_hs : UniqueDiffOnLeaves s)
    (hrs : r ⊆ s) (hf : SmoothOn 1 f s) (q : Equation Y) :
    (q.pullW f r).AgreesOn (q.pullW f s) r := by
  constructor <;> intro x hx
  · simp only [pullW, Solder.pullWithin]
    rw [diffWithin_mono hx hr (hf _ (hrs hx)) hrs]
  · simp only [pullW, Connection.pullWithin]
    rw [diffWithin_mono hx hr (hf _ (hrs hx)) hrs]
  · rfl

omit [RegularModel Y ⊤] in
theorem pullW_of_isOpen (hs : IsOpen s) (f : X → Y) (q : Equation Y) :
    (q.pullW f s).AgreesOn (q.pull f) s := by
  constructor <;> intro x hx
  · simp only [pull, pullW, Solder.pullWithin]
    rw [diffWithin_of_mem f (hs.mem_nhds hx)]
  · simp only [pull, pullW, Connection.pullWithin]
    rw [diffWithin_of_mem f (hs.mem_nhds hx)]
  · rfl

theorem pull_comp_on {g : Y → Z}
    (hg : ∀ x ∈ s, SmoothAt 1 g (f x)) (hf : ∀ x ∈ s, SmoothAt 1 f x) (q : Equation Z) :
    (q.pull (g ∘ f)).AgreesOn ((q.pull g).pull f) s :=
  ⟨fun x hx => Connection.pullWithin_comp (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ
      (hg x hx) (hf x hx) (mapsTo_univ _ _) q.solderForm,
   fun x hx => Connection.pullWithin_comp (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ
      (hg x hx) (hf x hx) (mapsTo_univ _ _) q.rotationConnection,
   fun _ _ => rfl⟩

theorem pull_frame_on {a : Y → SO4}
    (hf : ∀ x ∈ s, SmoothAt 1 f x) (ha : ∀ x ∈ s, P.SmoothBundleMapAt Q 1 a (f x)) (q : Equation Y) :
    ((q.frame P Q a).pull f).AgreesOn
      ((q.pull f).frame (P.pull f) (Q.pull f) (a ∘ f)) s :=
  ⟨fun _ _ => rfl,
   fun x hx => (Bundle.gaugeWithin_pullWithin (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (hf x hx)
     (mapsTo_univ _ _) (ha x hx) q.rotationConnection).symm,
   fun _ _ => rfl⟩

theorem pull_id (q : Equation X) : q.pull id = q :=
  agreesOn_univ.mp (pullW_id uniqueDiffOnLeaves_univ q)

theorem pull_comp {g : Y → Z} (hg : Smooth 1 g) (hf : Smooth 1 f) (q : Equation Z) :
    q.pull (g ∘ f) = (q.pull g).pull f :=
  agreesOn_univ.mp <| pullW_comp uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ hg.smoothOn hf.smoothOn (mapsTo_univ _ _) q

theorem pull_frame {a : Y → SO4} (hf : Smooth 1 f) (ha : P.SmoothBundleMap Q 1 a) (q : Equation Y) :
    (q.frame P Q a).pull f = (q.pull f).frame (P.pull f) (Q.pull f) (a ∘ f) :=
  agreesOn_univ.mp <| pullW_frameW uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ hf.smoothOn (mapsTo_univ _ _) ha.smoothBundleMapOn q

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem RegularBackgroundOn.pullW (hq : q.RegularBackgroundOn P t) (hs : UniqueDiffOnLeaves s)
    (ht : UniqueDiffOnLeaves t)
    (hf : SmoothOn ⊤ f s) (hm : MapsTo f s t)
    (hi : ∀ x ∈ s, (diffWithin f s x).IsInvertible) (hP : P.RegularOn ⊤ t) :
    (q.pullW f s).RegularBackgroundOn (P.pull f) s where
  solder _ hx := (hq.solder _ (hm hx)).pullWithin hx hs (hf _ hx)
    (eventually_mem_nhdsWithin.mono fun _ h => hm h) (hi _ hx)
  alpha _ hx := (hq.alpha _ (hm hx)).pullWithin hx hs ht (hf _ hx) hm
    ((hP _ (hm hx)).of_le le_top)
  prescription := hq.prescription.comp hf hm

omit [FiniteDimensional ℝ F] in
theorem RegularBackground.pull (hq : q.RegularBackground P) (hf : Smooth ⊤ f)
    (hi : ∀ x, (diff f x).IsInvertible) (hP : P.Regular ⊤) :
    (q.pull f).RegularBackground (P.pull f) :=
  hq.pullW uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ hf.smoothOn (mapsTo_univ _ _) (fun _ _ => hi _) hP.regularOn

omit [FiniteDimensional ℝ F] in
theorem RegularBackgroundOn.pull (hq : q.RegularBackgroundOn P t) (hs : IsOpen s) (ht : IsOpen t)
    (hf : SmoothOn ⊤ f s) (hm : MapsTo f s t)
    (hi : ∀ x ∈ s, (diff f x).IsInvertible) (hP : P.RegularOn ⊤ t) :
    (q.pull f).RegularBackgroundOn (P.pull f) s := by
  refine (hq.pullW (uniqueDiffOnLeaves_of_isOpen hs) (uniqueDiffOnLeaves_of_isOpen ht) hf hm (fun x hx => ?_) hP).congr
    (pullW_of_isOpen hs f q).symm
  rw [diffWithin_of_mem f (hs.mem_nhds hx)]
  exact hi x hx

end Pull

section Frame

variable {P Q R : Bundle X SO4} {q q' : Equation X} {a b : X → SO4}

omit [RegularModel X ⊤] in
theorem metric_frameW : (q.frameW P Q a s).metric = q.metric :=
  Solder.metric_rotate _ _

omit [RegularModel X ⊤] in
theorem frameW_one (P : Bundle X SO4) (q : Equation X) (s : Set X) :
    q.frameW P P 1 s = q := by
  apply Equation.ext
  · funext x
    simp only [frameW, Solder.rotate, Pi.one_apply, map_one]; rfl
  · exact Bundle.gaugeWithin_one
  · funext x; exact Prescription.rotate_one _ _ _

theorem frameW_mul (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularOn 1 s) (hQ : Q.RegularOn 1 s) (hR : R.RegularOn 1 s)
    (ha : P.SmoothBundleMapOn Q 1 a s) (hb : Q.SmoothBundleMapOn R 1 b s) (q : Equation X) :
    (q.frameW P R (b*a) s).AgreesOn ((q.frameW P Q a s).frameW Q R b s) s := by
  constructor <;> intro x hx
  · simp only [frameW, Solder.rotate, Pi.mul_apply, map_mul]; rfl
  · exact (Bundle.gaugeWithin_gaugeWithin hx hs (hP x hx) (hQ x hx) (hR x hx) (ha x hx) (hb x hx) q.rotationConnection).symm
  · exact Prescription.rotate_mul _ _ _ _ _

theorem AgreesOn.frameW_congr {P' Q' : Bundle X SO4}
    (h : q.AgreesOn q' s) (hP : P.AgreesOn P' s) (hQ : Q.AgreesOn Q' s) (ha : EqOn a b s) :
    (q.frameW P Q a s).AgreesOn (q'.frameW P' Q' b s) s := by
  constructor <;> intro x hx
  · simp only [frameW, Solder.rotate, h.theta hx, ha hx]
  · exact (hP x hx).gaugeWithin_congr (hQ x hx)
      (by rw [insert_eq_of_mem hx]; exact ha.eventuallyEq_nhdsWithin) (h.alpha hx)
  · simp only [frameW, h.prescription hx, ha hx]

theorem AgreesOn.frameW (h : q.AgreesOn q' s) :
    (q.frameW P Q a s).AgreesOn (q'.frameW P Q a s) s :=
  h.frameW_congr .rfl .rfl (fun _ _ => rfl)

theorem frameW_congr (ha : EqOn a b s) :
    (q.frameW P Q a s).AgreesOn (q.frameW P Q b s) s :=
  (AgreesOn.refl _ _).frameW_congr .rfl .rfl ha

theorem frameW_mono {r : Set X} (hr : UniqueDiffOnLeaves r) (hs : UniqueDiffOnLeaves s)
    (hrs : r ⊆ s) (ha : P.SmoothBundleMapOn Q 1 a s) :
    (q.frameW P Q a r).AgreesOn (q.frameW P Q a s) r :=
  ⟨fun _ _ => rfl,
   fun _ hx => Bundle.gaugeWithin_mono_of_mem_nhdsWithin hx hr hs
     (mem_of_superset self_mem_nhdsWithin hrs) (ha _ (hrs hx)),
   fun _ _ => rfl⟩

theorem frameW_of_isOpen (hs : IsOpen s) :
    (q.frameW P Q a s).AgreesOn (q.frame P Q a) s :=
  ⟨fun _ _ => rfl, fun _ hx => Bundle.gaugeWithin_of_mem_nhds (hs.mem_nhds hx), fun _ _ => rfl⟩

theorem frame_mul_on
    (hP : ∀ x ∈ s, P.RegularAt 1 x) (hQ : ∀ x ∈ s, Q.RegularAt 1 x) (hR : ∀ x ∈ s, R.RegularAt 1 x)
    (ha : ∀ x ∈ s, P.SmoothBundleMapAt Q 1 a x) (hb : ∀ x ∈ s, Q.SmoothBundleMapAt R 1 b x) (q : Equation X) :
    (q.frame P R (b*a)).AgreesOn ((q.frame P Q a).frame Q R b) s := by
  constructor <;> intro x hx
  · simp only [frame, frameW, Solder.rotate, Pi.mul_apply, map_mul]; rfl
  · exact (Bundle.gaugeWithin_gaugeWithin (mem_univ _) uniqueDiffOnLeaves_univ (hP x hx) (hQ x hx) (hR x hx)
      (ha x hx) (hb x hx) q.rotationConnection).symm
  · exact Prescription.rotate_mul _ _ _ _ _

omit [RegularModel X ⊤] in
theorem frame_one (P : Bundle X SO4) (q : Equation X) : q.frame P P 1 = q := frameW_one _ _ _

theorem frame_mul (hP : P.Regular 1) (hQ : Q.Regular 1) (hR : R.Regular 1)
    (ha : P.SmoothBundleMap Q 1 a) (hb : Q.SmoothBundleMap R 1 b) (q : Equation X) :
    q.frame P R (b*a) = (q.frame P Q a).frame Q R b :=
  agreesOn_univ.mp <| frameW_mul uniqueDiffOnLeaves_univ hP.regularOn hQ.regularOn hR.regularOn ha.smoothBundleMapOn hb.smoothBundleMapOn q

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem RegularBackgroundOn.frameW (hq : q.RegularBackgroundOn P s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularOn ⊤ s) (hQ : Q.RegularOn ⊤ s) (ha : P.SmoothBundleMapOn Q ⊤ a s) :
    (q.frameW P Q a s).RegularBackgroundOn Q s where
  solder x hx := (hq.solder x hx).rotate (ha x hx)
  alpha x hx := (hq.alpha x hx).gaugeWithin hx hs (hP x hx) (hQ x hx) (ha x hx)
  prescription := hq.prescription.rotate ha

omit [FiniteDimensional ℝ E] in
theorem RegularBackground.frame (hq : q.RegularBackground P)
    (hP : P.Regular ⊤) (hQ : Q.Regular ⊤) (ha : P.SmoothBundleMap Q ⊤ a) :
    (q.frame P Q a).RegularBackground Q :=
  hq.frameW uniqueDiffOnLeaves_univ hP.regularOn hQ.regularOn ha.smoothBundleMapOn

omit [FiniteDimensional ℝ E] in
theorem RegularBackgroundOn.frame (hq : q.RegularBackgroundOn P s) (hs : IsOpen s)
    (hP : P.RegularOn ⊤ s) (hQ : Q.RegularOn ⊤ s) (ha : P.SmoothBundleMapOn Q ⊤ a s) :
    (q.frame P Q a).RegularBackgroundOn Q s :=
  (hq.frameW (uniqueDiffOnLeaves_of_isOpen hs) hP hQ ha).congr (frameW_of_isOpen hs).symm

end Frame

end Monopole.Equation
end Yamabe

end

end OAI
