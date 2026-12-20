/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Shutter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Aperture

variable {z : Station} {s t : Slot} {p : HPrime} {k : ℕˢ}

theorem lens_match_iff (g : z.Pairing s t p k) {x} (hx : z.Width x)
    (hw : (s.t + t.t)*p.log = x)
    {i : Obs z.G} (a : (z.Y s p .canon).El i) (b : (z.Y t p .canon).El i) :
    z.lo s t p a = z.hi s t p b ↔
    ∃ c : (z.Vy x p).El i, c ∈ₕ (z.arc p x s.a s.b).range ∧
        z.ey s p x c = a ∧ z.ey t p x c = b := by
  have base : z.lo s t p a = z.hi s t p b ↔
      a.pair b ∈ₕ ((z.lo s t p).copair (-(z.hi s t p))).ker := by
    simp [Hom.mem_ker, ←sub_eq_add_neg, sub_eq_zero]
  rw [base, ←z.ey_joint g hx hw, Hom.mem_image]
  simp

variable {r : Aperture}

@[internal] def paired (z : Params) (s t : Slot) (p : HPrime) := ∃ k, z.Pairing s t p k

@[legal] theorem legal_paired (z : Params) : Legal (paired z) := by
  legal_intro I s hs t ht p hp
  obtain ⟨s,rfl⟩ := hs.internal
  obtain ⟨t,rfl⟩ := ht.internal
  obtain ⟨p,rfl⟩ := hp.internal
  rw [plot_prop]
  unfold IsPredicate
  standardize
  exact ⟨_,fun _ => Iff.rfl⟩

def Sees (r : Aperture) (z : Station) (s t : Slot) :=
  r.Fits z s ∧ r.Fits z t ∧ paired z.toParams s t r.p

@[legal] theorem legal_Sees : Legal (fun r => Sees r z) := by unfold Sees; legal

theorem Sees.matched (h : r.Sees z s t) {i : Obs z.G}
    {a : (z.Y s r.p .canon).El i} {b : (z.Y t r.p .canon).El i}
    (e : z.lo s t r.p a = z.hi s t r.p b) : r.shutter z s a = r.shutter z t b := by
  obtain ⟨hs,ht,k,g⟩ := h
  let x := (s.t + t.t)*r.p.log
  have hx : z.Width x := by unfold x; rtrop [z.log_mod _ hs.ok.has]
  have hw : r.w ≤ₐ[z.sharp.v] x := by
    unfold x; rw [add_mul]
    exact hs.ww.trans (by trop)
  obtain ⟨c,-,rfl,rfl⟩ := (lens_match_iff g hx rfl _ _).mp e
  rw [←Hom.comp_apply, ←Hom.comp_apply, hs.shutter_ey hx hw, ht.shutter_ey hx hw]

theorem Sees.descends (h : r.Sees z s t) :
    (z.lo s t r.p).ker ≤ (r.shutter z s).ker := by
  intro i x hx
  rw [Hom.mem_ker]
  rw [h.matched (b := 0) (by rw [Hom.mem_ker.mp hx, Hom.apply_zero]), Hom.apply_zero]

theorem Sees.lo_surj (h : r.Sees z s t) : (z.lo s t r.p).Surjective := by
  obtain ⟨k,g⟩ := h.2.2
  exact z.lo_surj g

open Classical in
def iris (r : Aperture) (z : Station) (s t : Slot) : z.Lens s t r.p ⟶ₕ r.chamber z :=
  if h : r.Sees z s t then (z.lo s t r.p).epiDesc (r.shutter z s) h.lo_surj h.descends else 0

@[legal] theorem legal_iris : Legal (fun r => iris r z) := by unfold iris; legal

theorem Sees.iris_lo (h : r.Sees z s t) :
    (r.iris z s t).comp (z.lo s t r.p) = r.shutter z s := by
  rw [iris,dite_eq_left h]
  ext; simp

theorem Sees.iris_hi (h : r.Sees z s t) :
    (r.iris z s t).comp (z.hi s t r.p) = r.shutter z t := by
  ext x
  obtain ⟨y,e⟩ := h.lo_surj (z.hi s t r.p x)
  rw [Hom.comp_apply, ←e, ←Hom.comp_apply, h.iris_lo]
  exact h.matched e

theorem Sees.iris_surj (h : r.Sees z s t) : (r.iris z s t).Surjective := by
  apply epi_outer (f := z.lo s t r.p)
  rw [h.iris_lo]
  exact h.1.shutter_surj

end Aperture
end OAI.NumberTheory.RankCircuits.Square
