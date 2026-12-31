module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Footage
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.MaskOps
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Cancellation for apertures

Peeling implies adding a common profile preserves and reflects
all comparisons of apertures. This is the preorder in P8 §72
(multiple pitches), here at a single evaluation.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Seat R K} {P : S.Peeler}
variable {C : R.Bundle} {p : Nat.Primes} {a b w : ℝ}
variable {e : S.P.Eval p} {F G H : Profile K.G}

namespace Rehearsal

variable [Arith.EvalRank] (h : S.Rehearsal P p)
include h

lemma len_aper (hw : F.mass ≤ w) :
    e.elength (S.aper C w p a b F) = Arith.width a b * (F.mass * C.rank) := by
  rw [aper, h.station_rehearsal.elength_sp, h.rk_slot' hw]

private lemma len_inc {U : Profile K.G}
    (hf : F.toFun ≤ᵐ[K.κ] U) (hg : G.toFun ≤ᵐ[K.κ] U) (hw : (H+U).mass ≤ w) :
    e.elength (S.aper C w p a b (H+F) ⊓ S.aper C w p a b (H+G)) =
      Arith.width a b * (H.mass * C.rank) +
      e.elength (S.aper C w p a b F ⊓ S.aper C w p a b G) := by
  have ht := hw
  rw [Profile.mass_add] at ht
  have hh := (le_add_of_nonneg_right U.mass_nonneg).trans ht
  have hu := (le_add_of_nonneg_left H.mass_nonneg).trans ht
  have hf' : (H+F).toFun ≤ᵐ[K.κ] (H+U).toFun :=
    hf.mono fun _ k => add_le_add le_rfl k
  have hg' : (H+G).toFun ≤ᵐ[K.κ] (H+U).toFun :=
    hg.mono fun _ k => add_le_add le_rfl k
  have r := h.lrel_aper (C:=C) (a:=a) (b:=b) e H F
  have s := h.lrel_aper (C:=C) (a:=a) (b:=b) e H G
  rw [← h.len_aper (a:=a) (b:=b) (C:=C) (e:=e) hh]
  apply le_antisymm
  · exact h.peel_length
      ((h.base_aper hf' hw).inf (h.base_aper hg' hw))
      ((h.base_aper hf hu).inf (h.base_aper hg hu))
      hh ((h.calcL e).inf r s)
  · have i := h.peel_length
      ((h.base_aper hf' hw).sup (h.base_aper hg' hw))
      ((h.base_aper hf hu).sup (h.base_aper hg hu))
      hh ((h.calcL e).sup r s)
    simp only [Pi.sup_apply] at i
    have j := e.elength_mod (S.aper C w p a b F) (S.aper C w p a b G)
    have k := e.elength_mod (S.aper C w p a b (H+F)) (S.aper C w p a b (H+G))
    rw [h.len_aper hh] at i ⊢
    rw [h.len_aper ((mass_le hf).trans hu), h.len_aper ((mass_le hg).trans hu)] at j
    rw [h.len_aper ((mass_le hf').trans hw), h.len_aper ((mass_le hg').trans hw),
      Profile.mass_add, Profile.mass_add] at k
    linarith only [i,j,k]

lemma cancel (hw : (F ⊔ G).mass + H.mass ≤ w) :
    e.ele (S.aper C w p a b (F+H)) (S.aper C w p a b (G+H)) ↔
      e.ele (S.aper C w p a b F) (S.aper C w p a b G) := by
  have hf : F.toFun ≤ᵐ[K.κ] (F ⊔ G).toFun := .of_forall fun _ => le_sup_left
  have hg : G.toFun ≤ᵐ[K.κ] (F ⊔ G).toFun := .of_forall fun _ => le_sup_right
  have hi := (add_le_add (mass_le hf) le_rfl).trans hw
  have hw' : (H+(F ⊔ G)).mass ≤ w := by rwa [Profile.mass_add, add_comm]
  have hw'' : (H+F).mass ≤ w := by rwa [Profile.mass_add, add_comm]
  unfold Arith.Place.Eval.ele
  rw [add_comm F H, add_comm G H, h.len_inc hf hg hw',
    h.len_aper hw'', h.len_aper ((le_add_of_nonneg_right H.mass_nonneg).trans hi),
    Profile.mass_add, add_mul, mul_add, add_le_add_iff_left]

end Rehearsal

/-- Stable aperture preorder at an evaluation. -/
def Subframe (S : Seat R K) (C : R.Bundle) (p : Nat.Primes) (a b : ℝ) (e : S.P.Eval p)
    (F G : Profile K.G) : Prop :=
  ∀ᶠ w in atTop, e.ele (S.aper C w p a b F) (S.aper C w p a b G)

lemma Subframe.trans (h : S.Subframe C p a b e F G) (k : S.Subframe C p a b e G H) :
    S.Subframe C p a b e F H :=
  (h.and k).mono fun _ z => z.1.trans z.2

namespace Rehearsal

variable (h : S.Rehearsal P p)
include h

lemma aper_mono (hw : 0 ≤ w) (le : F.toFun ≤ᵐ[K.κ] G) :
    S.aper C w p a b F ≤ S.aper C w p a b G :=
  h.station_rehearsal.sp_mono _ _ _ _ (h.slot_mono C hw le)

lemma subframe_mono (le : F.toFun ≤ᵐ[K.κ] G) :
    S.Subframe C p a b e F G :=
  (eventually_ge_atTop (0:ℝ)).mono fun _ hw => e.ele_of_le (h.aper_mono hw le)

lemma subframe_cross {j} (t : Twin K p j F G) (d : S.Cross p j e F G (b-a)) :
    S.Subframe C p a b e F G :=
  (eventually_ge_atTop (F.mass+G.mass)).mono fun _ hw => h.cross C h.hp t hw d

lemma of_subframe (le : S.Subframe C p a b e F G) (hf : F.mass ≤ w) (hg : G.mass ≤ w) :
    e.ele (S.aper C w p a b F) (S.aper C w p a b G) := by
  obtain ⟨W,m,hw⟩ := (le.and (eventually_ge_atTop w)).exists
  obtain ⟨q,hq,i,j⟩ := (h.frequently_retained.and_eventually
    ((h.cof_shuttle C h.hp F).and (h.cof_shuttle C h.hp G))).exists
  rw [← (i hq hf hw).carry, ← (j hq hg hw).carry]
  exact m.pull _

variable [Arith.EvalRank]

lemma subframe_add (le : S.Subframe C p a b e F G) (H) :
    S.Subframe C p a b e (F+H) (G+H) :=
  (le.and (eventually_ge_atTop ((F ⊔ G).mass+H.mass))).mono
    fun _ u => (h.cancel u.2).mpr u.1

lemma subframe_add_add {F' G'} (le : S.Subframe C p a b e F G)
    (le' : S.Subframe C p a b e F' G') :
    S.Subframe C p a b e (F+F') (G+G') := by
  refine (h.subframe_add le F').trans ?_
  rw [add_comm G F', add_comm G G']
  exact h.subframe_add le' G

end Rehearsal
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
