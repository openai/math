/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Lobe
public import OAI.NumberTheory.RankCircuits.Collision.PatchKit
public import OAI.NumberTheory.RankCircuits.Collision.Soundcheck

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

open Square.Prism
namespace Compass

variable [SQ.Passage]

lemma demonstrated (u : Por.Span F ξ ε) (P Q : Phrase)
    (e : Assembly.Return) (hp : e.p ∈ airspace z)
    (pair : e.Pair Q.q P.q) (d : P.d = Q.d) {χ} (hc : Allowed z χ) :
    Demonstrated e.prime (QS 30000) (R.side P χ) (R.side Q χ)
      ε ξ (std (8 * e.error Q.d z.E.θ)) := by
  have t := R.snapshot e.p
  have he := R.eps.1
  have l := P.q.sized he
  have r := Q.q.sized he
  have hz := t.horizon l
  refine ⟨R.reel P Q χ e.prime,_,hz.1,hz.2.1,?_,?_⟩
  · intro w wp wc ew s t' h
    change Cell ξ (P.q.slot ε) (Q.q.slot ε) s t' at h
    have sw : SafeWidth e.prime (P.q.slot ε) (QS 30000) w :=
      ⟨wp,by trop [R.tangent],wc⟩
    have ws := h.safeWidth sw
    obtain ⟨sl,tr⟩ := h.sizes l r
    obtain ⟨f,g⟩ := t.fits sl ws tr (h.bond (pair.bond he))
    have W : Size w ε := ⟨wp,t.width sl ws,ew⟩
    have H : Size (aperture e.prime w s).h ε := t.depth sl ws
    have hs := Lobe.low h he e
    have ht := Lobe.high h pair he
    obtain ⟨y,hy,x1,x2⟩ := Lobe.pitches h pair he
    have S : Session R (lobe e s) := ⟨hp,Lobe.well h he e⟩
    have a := S.patch_cell u W H hs f
    have b := S.patch_cell u W H ht g
    have ev : Even e.gapN := ⟨e.k,two_mul _⟩
    have nn : 0 ≤ 8*e.error Q.d z.E.θ := mul_nonneg (by norm_num) (e.error_nn ..)
    exact (Session.tapped (S:=S) W H hs f).tests (P:=P) (Q:=Q) (Session.tapped (S:=S) W H ht g)
      a.console b.console (a.anchor χ) (b.even e.gapN hc (zero_add _) ev)
      h.left h.right x1 x2 nn
      (counter S e rfl pair d rfl hy (by unfold Assembly.Return.gapN; push_cast; ring))
  · intro w wp wc m s v h
    change Cell ξ (P.q.slot ε) (Q.q.slot ε) s v at h
    have sw : SafeWidth e.prime (P.q.slot ε) (QS 30000) w := ⟨wp,m,wc⟩
    exact R.suffix P Q (t.low (h.sizes l r).1 (h.safeWidth sw)).ok

end Compass
end OAI.NumberTheory.RankCircuits.Collision
