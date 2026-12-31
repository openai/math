module

public import OAI.NumberTheory.Langlands.WireSys.Sub.IsInclusion.Inclusion
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Lifting between resolutions

In particular inclusions.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {C : Ac} {R S : Arith}

namespace BasedAddMap

variable {F : AF C R.B} {G : AF C S.B}
    (m : BasedAddMap F G) {X : C}

@[simp] theorem reframe_giso (X : C) :
    (m.bundle (F.bundle X)).form.reframe (m.giso X) = (G.bundle X).form := by
  rw [Form.reframe_eq_iff, Bundle.integral_form, Bundle.integral_form]
  exact ⟨⟨(m.ciso X).hom, rfl⟩, ⟨(m.ciso X).inv, rfl⟩⟩

theorem d_cut_eq (p : (F.bundle X).Cut) :
    (G.bundle X).d (m.cut p) = (m.bundle (F.bundle X)).d (m.g.sub p) := by
  rw [cut, ← Bundle.d_form, ← m.reframe_giso, Form.d_reframe_push,
    Bundle.d_form]

end BasedAddMap

theorem BasedMap.d_cut [Tensor C] {F : TFun C R.B} {G : TFun C S.B}
    (m : BasedMap F G) (h : m.CutExact) {X : C} (p : (F.bundle X).Cut) :
    (G.bundle X).d (m.cut p) = (F.bundle X).d p :=
  (m.d_cut_eq p).trans (h ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.WireSys

open ArithmeticIntersections Arith

namespace ArithModel

variable {C : Ac.{0}} [Tensor C] {S T : WireSys C} {X : C}
  {M : S.ArithModel} {N : T.ArithModel}
  {c c' : Bool} {H : M.Resolution} {J : N.Resolution}

def Full.inducedEmb (h : M.Full) (N : T.ArithModel) (f : S.Emb T) :
    (M.R.wireOver M.F).Emb (N.R.wireOver N.F) :=
  N.emb.comp (f.comp (M.emb.inv h))

theorem Full.inducedEmb_cut (h : M.Full) (N : T.ArithModel) (f : S.Emb T)
    (p : S.pred X) : h.inducedEmb N f (M.cut p) = N.cut (f p) := by
  change N.emb (f (M.emb.inv h (M.emb p))) = N.emb (f p)
  erw [Emb.inv_app]

theorem Full.exists_lift_map [BasedLiftAPI c] (h : M.Full)
    (g : M.F.FormGenerates c) (N : T.ArithModel)
    (hc : c = true → N.R.FormComplete)
    (f : S.Emb T) (hd : ∀ ⦃X⦄ (p : S.pred X), M.d p ≠ ⊥ → N.d (f p) = M.d p) :
    ∃ m : BasedMap M.F N.F, M.Lifts N f m.toBasedTMap := by
  obtain ⟨m, hm⟩ := BasedLiftAPI.map M.F N.F (h.inducedEmb N f) g hc (by
    intro X q
    obtain ⟨p, rfl⟩ := h q
    rw [h.inducedEmb_cut]
    exact hd p)
  exact ⟨m, fun _ p => (hm _).trans (h.inducedEmb_cut N f p)⟩

theorem Full.exists_lift [BasedLiftAPI c] (h : M.Full)
    (g : M.F.FormGenerates c) (N : T.ArithModel)
    (hc : c = true → N.R.FormComplete)
    (f : S.Emb T) {a : ℝ}
    (hd : ∀ ⦃X⦄ (p : S.pred X), M.d p ≠ ⊥ → N.d (f p) = ↑a * M.d p) :
    ∃ m : BasedTMap M.F N.F, M.Lifts N f m ∧ m.Affine a 0 := by
  have ha : CutAffine M.F.toAF N.F.toAF (h.inducedEmb N f).toHom a 0 := by
    intro X q
    obtain ⟨p, rfl⟩ := h q
    intro hp
    rw [h.inducedEmb_cut, zero_mul, add_zero, EReal.coe_mul, EReal.coe_toReal _ hp]
    · exact hd p hp
    · exact Bundle.d_ne_top _ _
  obtain ⟨m, hm, ha⟩ := BasedLiftAPI.tensor M.F N.F
    (h.inducedEmb N f).toHom g hc ha (h.inducedEmb N f).compat
  exact ⟨m, fun _ p => (hm _).trans (h.inducedEmb_cut N f p), ha⟩

namespace Resolution.Valid

theorem d_eq (v : H.Valid c) (p : S.pred X) : H.d p = M.d p := by
  simpa only [v.realize_cut] using! (H.realize.d_cut v.cutExact (H.cut p)).symm

theorem lift_map [BasedLiftAPI c] (v : H.Valid c) (w : J.Valid c') (hc : c ≤ c')
    (f : S.Emb T)
    (hd : ∀ ⦃X⦄ (p : S.pred X), M.d p ≠ ⊥ → N.d (f p) = M.d p) :
    ∃ m : BasedMap H.F J.F, H.Lifts J.toArithModel f m.toBasedTMap :=
  v.full.exists_lift_map v.generates _
    (fun ht => w.complete (show c' = ⊤ from top_unique (show true ≤ c' from ht ▸ hc)))
    f (by intro X p; rw [v.d_eq, w.d_eq]; exact hd p)

theorem lift [BasedLiftAPI c] (v : H.Valid c) (w : J.Valid c') (hc : c ≤ c')
    (f : S.Emb T) {a : ℝ}
    (hd : ∀ ⦃X⦄ (p : S.pred X), M.d p ≠ ⊥ → N.d (f p) = ↑a * M.d p) :
    ∃ m : BasedTMap H.F J.F, H.Lifts J.toArithModel f m ∧ m.Affine a 0 :=
  v.full.exists_lift v.generates _
    (fun ht => w.complete (show c' = ⊤ from top_unique (show true ≤ c' from ht ▸ hc)))
    f (by intro X p; rw [v.d_eq, w.d_eq]; exact hd p)

theorem cutExact_of_lifts [BasedTestAPI] (v : H.Valid c) (w : J.Valid c')
    (m : BasedMap H.F J.F) {f : S.Emb T}
    (hl : H.Lifts J.toArithModel f m.toBasedTMap)
    (hd : ∀ ⦃X⦄ (p : S.pred X), N.d (f p) = M.d p) :
    m.CutExact :=
  BasedTestAPI.cutExact m v.generates (by
    intro X q
    obtain ⟨p, rfl⟩ := v.full q
    rw [hl]
    exact (w.d_eq _).trans ((hd _).trans (v.d_eq _).symm))

end Resolution.Valid
end ArithModel

namespace Sub

variable {R : Arith} [R.NeutralTensor] {U V : R.wires.Sub} {c c' : Bool}

theorem exists_inclusion [BasedLiftAPI c] (h : U ≤ V) (hc : c ≤ c')
    (v : (U.horiz c).Valid c) (w : (V.horiz c').Valid c') :
    ∃ m : BasedMap (U.horiz c).F (V.horiz c').F, U.IsInclusion V m := by
  obtain ⟨m, hm⟩ := v.lift_map w hc (inclusion h) (fun _ _ _ => rfl)
  exact ⟨m, h, hm⟩

variable {m : BasedMap (U.horiz c).F (V.horiz c').F}

theorem IsInclusion.cutExact [BasedTestAPI] (hm : U.IsInclusion V m)
    (v : (U.horiz c).Valid c) (w : (V.horiz c').Valid c') :
    m.CutExact := by
  obtain ⟨_, hl⟩ := hm
  exact v.cutExact_of_lifts w m hl (fun _ _ => rfl)

end Sub
end OAI.NumberTheory.Langlands.WireSys
