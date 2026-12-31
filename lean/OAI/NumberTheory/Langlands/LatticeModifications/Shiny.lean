module

public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Sheen
import OAI.NumberTheory.Langlands.LatticeModifications.TenderLinear
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Real transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG Lab

variable {ι σ : Type} {L : Lab ι} {M : Lab σ} [BookLaw]

theorem Lab.Venue.License.late_real {V : Venue M} {p : Route ι σ}
    (v : V.License L p) {q} (b : V.Through (p L.base) q)
    (h : ∀ x, (q x).im = 0) (x) :
    (V.late L p q x).im = 0 := by
  have t := v.stock.inPrint
  obtain ⟨x,⟨i⟩⟩ := t.valid.exists_rep x
  rw [← (v.late b).isCharge.iso i]
  have z := (b.defer.summable t).tendsto t.valid x
  exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp z)
    (tendsto_const_nhds.congr fun _ => (h _).symm)

theorem Scene.Tender.real {V : Venue M} {p : Route ι σ}
    {A : Scene L} {m g q w} (s : A.Tender m V p g q w)
    (v : V.License L p) (b : V.Through (p L.base) q)
    (h : ∀ x, (q x).im = 0) (x) :
    (w x).im = 0 := by
  obtain ⟨_,_,_,rfl⟩ := s
  rw [DMap.collect_apply,Complex.real_smul, Complex.mul_im, v.late_real b h]
  simp

namespace BP

variable {A : Scene L} {m : Seal.Mode} {p : Route ι σ} {X : Gadget A M}
  {a : Venue.Writer σ} {k : ℝ} {wage : (A.sec m).C.Obj → ℂ}

omit [BookLaw] in
theorem Credit.tender (h : Credit m p X (some a) k wage) :
    X.V.Through (p L.base) (X.V.draw a) ∧
      A.Tender m X.V p X.g (X.V.draw a) wage :=
  let ⟨q,i,f,t,e⟩ := h
  (show q = X.V.draw a from funext e) ▸ And.intro (f.through i) t

theorem Credit.unique [SealLaw] {wage' k'}
    (h : Credit m p X (some a) k wage)
    (h' : Credit m p X (some a) k' wage')
    (v : Valid m p X) :
    wage = wage' :=
  h.tender.2.unique v.ready v.license h.tender.1 h'.tender.2

theorem Credit.real (h : Credit m p X (some a) k wage) (v : Valid m p X)
    (r : ∀ x, (a (X.V.P.χ x)).im = 0) (x) :
    (wage x).im = 0 :=
  h.tender.2.real v.license h.tender.1 r x

theorem Credit.smul (h : Credit m p X (some a) k wage) (v : Valid m p X)
    (z : ℂ) :
    Credit m p X (some (z • a)) (‖z‖ * k) (z • wage) := by
  obtain ⟨_,i,f,t,e⟩ := h
  have b := f.through i
  refine ⟨_,(b.smul z).isCharge, f.smul z, t.smul v.license b z, fun x => ?_⟩
  rw [Pi.smul_apply,e x,LinearMap.smul_apply]

end BP

/- Real pricing on positive rational labels suffices to get real readings. -/
omit [BookLaw] in
theorem Regalia.correction_real_pos [Finite σ] (p : Regalia ι)
    (u : ι → σ → ℝ) (d : σ → ℝ) (a : MvPolynomial σ ℂ)
    (r : ∀ y, M.Pos (qr y) → (MvPolynomial.eval (rc (qr y)) a).im = 0) :
    (p.correction u d a).im = 0 := by
  refine p.correction_real u d a (M.determining_qpos.ext ?_)
  rintro _ ⟨y,h,rfl⟩
  rw [Regalia.eval_conj,Complex.conj_eq_iff_im]
  exact r y h

end OAI.NumberTheory.Langlands.LatticeModifications
