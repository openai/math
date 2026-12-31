module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Rotate
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Marker.Fits.SampleFit

/-! Awning law via width adjustment and Marker fit. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle Marker
open Matrix
open scoped Ac Space

set_option autoImplicit false

variable {n Λ : Type} [Fintype n] {T : Shifts Λ n} {l : Λ}

variable [Phases] [Division] [TorsionData]
variable {C : Ac.{0}} [Abel C] [Space C] {Y : C}

omit [Fintype n] in
lemma Marker.Fits.congr {W} {A : Curves n Y} {F F'} (h : Fits W A F)
    (e : ∀ p ≠ 0, F' p = F p) :
    Fits W A F' where
  iso hp s := by rw [e _ hp]; exact h.iso hp s
  mem hp hw _ _ _ hg x := by rw [e _ hp]; exact h.mem hp hw hg x
  coordinates := {
    commute hp hq x y := by rw [e _ hp,e _ hq]; exact h.coordinates.commute hp hq x y
    pair hp := by rw [e _ hp]; exact h.coordinates.pair hp
    norm hp := by rw [e _ hp]; exact h.coordinates.norm hp
    neg hp x := by rw [e _ hp,e _ (neg_ne_zero.mpr hp)]; exact h.coordinates.neg hp x
    add hp hq hs a b s r t := by
      rw [e _ hp,e _ hq,e _ hs]
      exact h.coordinates.add hp hq hs ..}

namespace Awning.Panel

variable {A : Curves n Y} {v : Slider n Y} (h : Panel T l A v)

lemma line {p d u f} (hw : wide T l p d) (hf : f ∈ h.rotate p d u) :
    Marker.Line h.rotate p d u f := by
  refine ⟨fun _ => hf, fun hp => ?_⟩
  subst p
  rw [h.mem] at hf
  exact h.blank (by simpa using hw.2 l) (by simpa [along,h.fits.same,deg] using hf)

variable [Fintype Λ] [PhaseLaws] [UnaryLaws] [TorsionLaws]

lemma shows (hs : (T l).IsSymm) {F}
    (hF : Fits (wide T l) h.rotate F) (hz : ∀ s, F 0 s = 0) :
    Shows T l A v ⟨T l,F,v 0⟩ where
  bundle := {
    symm := hs
    coordinates := hF.coordinates
    iso := hF.iso
    v_iso := h.fits.iso _
    deck := by
      intro a k hk
      change Code.deck (T l) 0 k a • v 0 (a+k) = v 0 a
      rw [h.fits.phase hs _ _ hk, smul_inv_smul₀ (deck_ne _ _ _ _)]
  }
  rate := rfl
  gauge := rfl
  zero := hz
  scan {J} _ q hp hd := by
    ext y
    let b : Bundle n Y := ⟨T l,F,v 0⟩
    have m (g) :
        g ∈ h.rotate q.p (q.actual b.T) (b.twistAt q) ↔
        (fun s => v 0 (along q.p q.a s) (g s)) ∈ A q.p q.degree q.u := by
      simpa [Hull.Query.actual,Bundle.twistAt,b] using
        (h.at_base (u:=b.twistAt q) (f:=g) (hd.wide l) q.a)
    rw [hF.sample (b:=b) h.rotated_high q hp (hd.wide l), Tape.mem_sample]
    constructor
    · rintro ⟨g,hg,e⟩
      exact ⟨_, (m _).mp hg, fun j => (e j).symm⟩
    · rintro ⟨f,hf,e⟩
      refine ⟨(fun s => v (along q.p q.a s) 0 (f s)),
        (m _).mpr (by simpa [h.fits.cancel] using hf), ?_⟩
      simpa [b,h.fits.cancel] using (fun j => (e j).symm)
  recover {p d} hp hd y := by
    simp only [orbit,Mor.seq_apply]
    constructor
    · intro e u g hg
      have hb := h.mem.mp (hF.mem hp (hd.wide l) (u:=u) (a:=0) (g:=g)
        (by simpa using hg) (y 0))
      simpa only [add_zero,add_sub_cancel_right, Space.map_smul, ← e] using hb
    intro h0 s
    let z t := v (along p 0 t) 0 (y t)
    have hz0 : z 0 = y 0 := by simp [z,along_zero,h.fits.same]
    have hz : F p s (z 0) = z s := hF.recover h.rotated_high hp (hd.wide l) z
      (fun u g hg => h.mem.mpr (by simpa [z,Space.map_smul,h.fits.cancel] using h0 _ _ hg)) s
    rw [hz0] at hz
    rw [hz]
    exact (h.fits.cancel ..).symm

end Awning.Panel

variable [PhaseLaws]

lemma Awning.Valid.system [Measured C] [Fintype Λ] {X : Λ → C}
    {A : ∀ l, Curves n (X l)} {v : ∀ l, Slider n (X l)}
    (h : Valid T A v) :
    Marker.System T (fun l => (h.panel l).rotate) where
  high l := (h.panel l).rotated_high
  symm := h.symm
  moment := h.moment
  surface {L B} hs := by
    obtain ⟨S,hm,hS⟩ := h.sky hs
    refine ⟨fun l => (h.panel l).fits.zoom (mp L *ᵥ ·) (S l), ?_, hm⟩
    intro l p hp a f hf
    have hf' := hS l _ ((h.panel l).fits.mem_zoom.mp hf) p hp a
    have hw := (up_surface hs hp).wide l
    rw [shifted,deg_add,deg_pull]
    apply (h.panel l).line hw
    have ht := twist_pull (T l) L 0 p a
    rw [mulVec_zero] at ht
    rw [(h.panel l).at_base hw (mp L *ᵥ a), add_sub_cancel_right,
      show (0 : Fin 2 → P) = 0+0 by simp,twist_add,ht,add_sub_cancel_right]
    simpa only [along_pull] using hf'

theorem awningLaw [UnaryLaws] [TorsionLaws] [Marker.Law] [Marker.Saturation] :
    AwningLaw where
  resolve h l := by
    classical
    have hs := h.system
    obtain ⟨F,hF⟩ := Law.fit (hs.high l) (Saturation.full hs l)
    exact ⟨_,(h.panel l).shows (h.symm l) (F:=fun p => if p = 0 then 0 else F p)
      (hF.congr fun _ hp => ite_eq_right hp) (by simp)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
