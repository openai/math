module

public import OAI.NumberTheory.Langlands.ResolutionResolution
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RatAbel
import OAI.NumberTheory.Langlands.Sq.SqBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDomain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.NumberTheory.Langlands.SegmentSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic

/-!
# Interval presentations of objects

Presentations use `Sq` (the interval together with identification of
the generic object with the quotient), and for code intervals a
`Segment` property on forms. So objects have presentations rather
than literally being interval expressions; conversely all endpoint
data are realized by such presentations.

Endpoints here internal = cuts in the retained system, via validity;
degree also agrees.
-/

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution

public noncomputable section

open ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {M : S.ArithModel}
  {H : M.Resolution} {close : Bool} {W : C}

theorem generic_interval (l u : (H.bundle W).Cut) (h : l ≤ u) :
    ∃ (X : H.R.G) (q : Sq (H.bundle W).gen X), q.lo = l ∧ q.hi = u :=
  ⟨_, Sq.interval l u, Sq.interval_lo h, Sq.interval_hi ..⟩

theorem code_interval {l u : (H.bundle W).Cut} (h : l ≤ u)
    (hl : (H.bundle W).d l ≠ ⊥) (hu : (H.bundle W).d u ≠ ⊥) :
    ∃ (A : H.R.Bundle) (q : Sq (H.bundle W).gen A.gen),
      (H.bundle W).form.Segment A.form q ∧ q.lo = l ∧ q.hi = u := by
  obtain ⟨X, q, rfl, rfl⟩ := generic_interval _ _ h
  obtain ⟨L, hs⟩ := (H.bundle W).form.exists_segment q
    (by rwa [Bundle.d_form]) (by rwa [Bundle.d_form])
  exact ⟨L.rep, q, by rwa [L.form_rep], rfl, rfl⟩

theorem Valid.presents_generic (h : H.Valid close) (X : H.R.G) :
    ∃ W, Nonempty (Sq (H.bundle W).gen X) := by
  obtain ⟨W, _, i, p, hi, hp⟩ := h.generates.generic X
  exact ⟨W, ⟨Sq.span i p hi hp⟩⟩

theorem Valid.presents_bundle (h : H.Valid false) (A : H.R.Bundle) :
    ∃ W q, (H.bundle W).form.Segment A.form q :=
  h.generates.interval A.form

theorem Valid.presents_code (h : H.Valid close) (A : H.R.Bundle) :
    ∃ (B : H.R.Bundle) (W : C) (q : Sq (H.bundle W).gen B.gen),
      (H.bundle W).form.Segment B.form q ∧ Nonempty (IsoA A.inRat B.inRat) := by
  obtain ⟨L, ⟨W, q, hs⟩, he⟩ := EMetric.mem_closure_iff.mp
    (h.generates.dense _ A.form) ⊤ (by simp)
  have r : A.Rat L.rep (IsoA.refl _).hom := by
    rw [← Bundle.pole_lt_top, L.form_rep]
    exact lt_of_le_of_lt (A.form.pole_aid_le_edist L) he
  exact ⟨L.rep, W, q, by rwa [L.form_rep], ⟨r.iso⟩⟩

theorem generic_unique {X Y : H.R.G} (p : Sq (H.bundle W).gen X)
    (q : Sq (H.bundle W).gen Y) (l : p.lo = q.lo) (u : p.hi = q.hi) :
    Nonempty (IsoA X Y) :=
  ⟨p.iso q (.refl _) (by simp [l]) (by simp [u])⟩

theorem code_unique {A B : H.R.Bundle}
    {p : Sq (H.bundle W).gen A.gen} {q : Sq (H.bundle W).gen B.gen}
    (hp : (H.bundle W).form.Segment A.form p)
    (hq : (H.bundle W).form.Segment B.form q)
    (l : p.lo = q.lo) (u : p.hi = q.hi) :
    Nonempty (IsoA A.inRat B.inRat) := by
  have s := p.square_iso q (.refl _) (by simp [l]) (by simp [u])
  have i := (A.integral_form B _).mp (hp.descend hq s (Form.integral_aid _))
  exact ⟨i.rat.iso⟩

end

end OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution
