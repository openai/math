module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Awning.Up

/-! Shift gauge to label width. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle Marker
open Matrix
open scoped Ac Space

set_option autoImplicit false

variable {n Λ : Type} [Fintype n] {T : Shifts Λ n} {l : Λ}

variable [Phases]
variable {C : Ac.{0}} [Abel C] [Space C] {Y : C}

namespace Slider.Fits

variable {S : Matrix n n ℤ} {v : Slider n Y} (h : v.Fits S)
include h

lemma seq_apply (a b c x) :
    v b c (v a b x) = v a c x := by rw [← Mor.seq_apply,h.seq]

lemma cancel (a b x) : v b a (v a b x) = x := by rw [h.seq_apply,h.same,Mor.aid_apply]

def zoom {I : Type} (r : I → n → P) (B : Tape I Y) : Tape I Y where
  src := B.src
  val i := B.val i ≫ₐ v (r i) 0
  detect := B.detect.imp (fun _ hd x y he => hd x y fun i hi => (h.iso (r i) 0).monic (by simpa only [Mor.seq_apply] using he i hi))

set_option backward.isDefEq.respectTransparency.types false in
lemma mem_zoom {I : Type} {r : I → n → P} {B : Tape I Y} {f} :
    f ∈ h.zoom r B ↔ (fun i => v 0 (r i) (f i)) ∈ B := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x, funext fun i => by simp [zoom,Tape.read,h.cancel]⟩
  · rintro ⟨x,hx⟩
    refine ⟨x, funext fun i => ?_⟩
    simp only [zoom,Tape.read,Mor.seq_apply]
    change v (r i) 0 (B.read x i) = f i
    rw [hx,h.cancel]

set_option backward.isDefEq.respectTransparency.types false in
lemma perfect {r : P → n → P} {B : Tape P Y} {d} (hb : Perfect B d) :
    Perfect (h.zoom r B) d := by
  intro _ _ t hd ht
  constructor
  · intro x y he; exact (hb t hd ht).1 (funext fun i => (h.iso (r (t i)) 0).monic
      (by simpa [zoom] using congrFun he i))
  · intro z; obtain ⟨x,hx⟩ := (hb t hd ht).2 (fun i => v 0 (r (t i)) (z i))
    refine ⟨x, funext fun i => ?_⟩
    simp only [zoom,Mor.seq_apply]
    have e : B.val (t i) x = v 0 _ (z i) := congrFun hx i
    rw [e,h.cancel]

end Slider.Fits

namespace Awning.Panel

variable [Division] [TorsionData]
variable {A : Curves n Y} {v : Slider n Y} (h : Panel T l A v)

/-- Adjusted family, width shifted. -/
def rotate : Curves n Y :=
  fun p d u => h.fits.zoom (along p 0) (A p (d-deg (T l) p) u)

variable {p : n → ℤ} {d : ℤ} {u : P} {f : P → El Y}

lemma mem :
    f ∈ h.rotate p d u ↔ (fun s => v 0 (along p 0 s) (f s)) ∈ A p (d-deg (T l) p) u :=
  h.fits.mem_zoom

lemma at_base (hw : wide T l p d) (a) :
    f ∈ h.rotate p d u ↔ (fun s => v 0 (along p a s) (f s)) ∈
      A p (d-deg (T l) p) (u-twist (T l) 0 p a) := by
  rw [h.mem]
  constructor
  · intro hf
    simpa [Slider.path,h.fits.seq_apply] using h.slide (up_of_wide hw) hf 0 a
  · intro hf
    simpa [Slider.path,h.fits.seq_apply,twist,mulVec_neg] using h.slide (up_of_wide hw) hf a 0

variable [PhaseLaws]

lemma rotated_high [Fintype Λ] : High (wide T l) h.rotate where
  exists_width p _ := by obtain ⟨_,hu⟩ := (up_final T p).exists; exact ⟨_,hu.wide _⟩
  pos _ hw := by simpa using hw.2 l
  step _ hw := Up.mono (up_of_wide hw) (by omega)
  perfect hp hw u := h.fits.perfect (by
    have hp' : Perfect _ _ := h.perfect (u:=u) hp (up_of_wide hw)
    rw [sub_add_cancel] at hp'; exact @hp')
  deck {p d u} _ hw _ hf s k hk := by
    apply (h.fits.iso 0 (along p 0 (s+k))).monic
    rw [Space.map_smul,
      h.deck (up_of_wide hw) (h.mem.mp hf) s hk,
      h.fits.line _ _ _ _ hk,Space.smul_apply]
    have e : twist (T l) 0 p 0 = 0 := by simp [twist]
    have := multiplier_mul (d-deg (T l) p) (deg (T l) p) u (0 : P) k s
    rw [sub_add_cancel,add_zero] at this
    rw [e,this,mul_smul,smul_inv_smul₀ (multiplier_ne _ _ _ _)]
  translate {p d u} _ hw _ hf a := by
    rw [h.at_base hw (along p 0 a),twist_along,
      show u + d*a - (twist (T l) 0 p 0 + deg (T l) p*a) =
        u + (↑(d-deg (T l) p) : P)*a by simp [twist]; ring]
    simpa only [← along_add,add_comm a] using h.shift (up_of_wide hw) (h.mem.mp hf) a
  period _ hw _ hf _ hk := by
    rw [h.mem]
    simpa only [Space.map_smul] using h.period (up_of_wide hw) (h.mem.mp hf) hk
  negate _ hw _ _ hf := by
    rw [h.mem]
    simpa [along,deg,mulVec_neg] using h.neg (up_of_wide hw) (h.mem.mp hf)
  mul {p d _} _ hw _ hf a := by
    rw [h.mem,add_sub_right_comm]
    simpa only [Space.map_smul] using h.mul (up_of_wide hw) (h.mem.mp hf) a

end Awning.Panel

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
