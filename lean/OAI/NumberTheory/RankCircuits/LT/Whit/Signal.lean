module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Act
public import OAI.NumberTheory.RankCircuits.LT.Arch.Pin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

variable {S : Set Primes} {ω : (Ade K)ˣ →* ℂ} {t : Tones K}
variable {f g : GL2 (Ade K) → ℂ}

lemma post_commutes {v : Place K} {y} (hy : v.readG y = 1) (x) :
    Commute (v.postG x) y := by
  refine Rooted.ext ?_
  change ∀ w : Place K, w.readG _ = w.readG _
  intro w
  rw [map_mul, map_mul]
  obtain rfl|ne := eq_or_ne w v
  · rw [hy, mul_one, one_mul]
  · rw [Place.readG_postG_of_ne ne, one_mul, mul_one]

namespace Singer

lemma vv_complex (hf : Singer S 1 t f) (ac : AllComplex K)
    (v : Spot K none) {x} (hx : v.place.readG x = 1) (hz : voice f x = 0)
    (y) : voice f (v.place.postG y * x) = 0 := by
  let e := (v.cplxG (ac v)).symm
  let p := v.place
  let c := (v.cplx (ac v)).symm
  let ψ := Ade.ψ.compAddMonoidHom (p.send.toAddMonoidHom.comp c.toAddMonoidHom)
  let W (g) := voice f (p.postG (e g) * x)
  suffices W = 0 by
    obtain ⟨g, rfl⟩ := e.surjective y; exact congrFun this g
  have cv := continuous_voice hf.continuous
  have cc : Continuous c := by
    refine Isometry.continuous (fun z w => ?_)
    rw [← v.cplx_isometry (ac v) (c z) (c w)]; simp only [c, RingEquiv.apply_symm_apply]
  have ce : Continuous e := map_continuous _
  refine Arch.pin (ψ := ψ) ((Ade.continuous_ψ).comp (p.continuous_send.comp cc))
    (fun x => Ade.norm_ψ _) (cv.comp ((p.continuous_postG.comp ce).mul continuous_const)) ?_ ?_ ?_ ?_ (by simpa [W])
  · obtain ⟨b, h⟩ := voice_bound hf.continuous hf.bounded
    exact ⟨b, fun g => h _⟩
  · intro z g
    have hu : e (upper z) = upper (c z) := map_upper c.toRingHom z
    unfold W; rw [map_mul, map_mul, hu, Place.postG_upper, mul_assoc, hf.vv_upper]
    rfl
  · intro z g
    have hu (z) : e (scalar z) = scalar (Units.map c.toRingHom z) := map_scalar c.toRingHom z
    unfold W
    rw [map_mul, map_mul, hu, Place.postG_scalar, mul_assoc, (scalar_commute ..).eq, hf.vv_center,
      MonoidHom.one_apply, one_mul]
  · intro h; funext g
    have H := congrFun (hf.vv_fixed (hf.knob v h)) (p.postG (e g)*x)
    rw [h.ade_complex _ (ac v), Amp.act, Amp.push_apply _ (by exact p.continuous_postG.comp ce)
      (by exact cv.comp (continuous_const.mul continuous_id))] at H
    unfold W Amp.act
    rw [← H]
    congr 1; funext z
    dsimp only
    rw [map_mul, map_mul, mul_assoc, (post_commutes hx _).eq, ← mul_assoc]

lemma vv_local {W : Amp (GL2 (Ade K))} (hf : Singer S ω t f)
    (h : W.Local (badPlaces K S))
    {x} (hx : Rooted (badPlaces K S)ᶜ x) (g) :
    W.act (fun y => voice f (y*x)) g = voice (W.act f) (g*x) := by
  rw [voice_act _ hf.continuous]
  have C := continuous_voice hf.continuous
  refine h.within (by exact C.comp (by fun_prop)) (by exact C.comp (by fun_prop)) ?_
  intro y hy
  dsimp only
  rw [mul_assoc, (hx.commute hy disjoint_compl_left).eq.symm, ← mul_assoc]

lemma vv_pin {W : Amp (GL2 (Ade K))} (hf : Singer S ω t f)
    (pad : Pad S W) (wf : W.act f = f)
    {x} (hx : Rooted (badPlaces K S)ᶜ x)
    {u} (hu : Rooted (badPlaces K S) (diagA u))
    (ne : voice f (diagA u * x) ≠ 0) :
    Amp.point (diagA u) * W = W := by
  refine (pad.pin (f := fun y => voice f (y*x))
    ((continuous_voice hf.continuous).comp (by fun_prop)) (fun y g => by rw [mul_assoc, hf.vv_upper])
    hu).resolve_left ?_
  rwa [hf.vv_local pad.rooted hx, wf]

lemma after_pad {W : Amp (GL2 (Ade K))} (hf : Singer S ω t f)
    (wf : W.act f = f) {g} (pg : Amp.point g * W = W) :
    (Amp.point g).act f = f := by
  rw [← wf, ← Amp.mul_act _ _ hf.continuous, pg]

lemma vv_slide {W : Amp (GL2 (Ade K))} (hf : Singer S ω t f)
    (pad : Pad S W) (wf : W.act f = f)
    {x} (hx : Rooted (badPlaces K S)ᶜ x)
    {u} (hu : Rooted (badPlaces K S) (diagA u))
    (ne : voice f (diagA u * x) ≠ 0) :
    voice f (diagA u * x) = voice f x := by
  rw [(hu.commute hx disjoint_compl_right).eq,
    ← Amp.point_act _ (continuous_voice hf.continuous),
    hf.vv_fixed (hf.after_pad wf (hf.vv_pin pad wf hx hu ne))]

lemma launch {W : ℕ → Amp (GL2 (Ade K))} (hf : Singer S ω t f)
    (pads : Pads S W)
    {x} (hx : Rooted (badPlaces K S)ᶜ x) (ne : voice f x ≠ 0) :
    ∀ᶠ n in atTop, Attuned S ω t (W n) := by
  have H : Tendsto (fun n => voice ((W n).act f) x) atTop (𝓝 (voice f x)) := by
    have := pads.limit (f := fun y => voice f (y*x))
      ((continuous_voice hf.continuous).comp (by fun_prop)) (fun y g => by rw [mul_assoc, hf.vv_upper])
    rw [one_mul] at this
    refine this.congr (fun n => ?_)
    simpa [Amp.act] using hf.vv_local (pads.pad n).rooted hx 1
  filter_upwards [H.eventually_ne ne] with n hn
  refine ⟨_, hf.act (pads.pad n).rooted, fun h => hn ?_, ?_⟩
  · rw [h, voice_zero]; rfl
  · rw [← Amp.mul_act _ _ hf.continuous, (pads.pad n).idem]
