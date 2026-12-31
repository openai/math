module

public import OAI.NumberTheory.Langlands.Probe.StepGlue
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# The cuts of the inverse limit and boundedness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Steps

open CategoryTheory Limits TriCat

private lemma conservative {C D : TriCat.{0}} {P : Price C} {Q : Price D}
    {F : C ⥤ D} (hf : Exact F) (hz : ∀ X, Q.Z (F.obj X) = P.Z X)
    {δ : ℝ} (hd : δ ≤ 1/2) (hs : P.Strict Q F δ) :
    ∀ X, IsZero (F.obj X) → IsZero X := by
  refine P.induction (δ := 1/2) (by norm_num) ?_ ?_
  · intro x y Y h w i z
    by_contra nz
    obtain ⟨_, _, pos, _⟩ := P.sector h (by linarith) i.1 i.2 nz
    rw [← hz, Q.Z_zero z, norm_zero] at pos
    exact (lt_irrefl _ pos)
  · intro p A X B t ia ib z
    have s := (t.ext.map hf).susp z
    have hi := hs.high t.high
    have lo := hs.low t.low
    have za := Q.isZero hi (Q.low_shift s lo (by linarith))
    have zb := s.isZero_iff.mpr za
    obtain ⟨e⟩ := t.ext.iso₂ (ia za)
    exact (ib zb).of_iso e

variable {C : TriCat.{0}} {T : Tower C}

lemma det (s : Steps T) (m : T.Milnor) {X : C} (z : IsZero (T.atObj 0 X)) :
    IsZero X := by
  have h (i : ℕ) : IsZero (T.atObj i X) := by
    induction i with
    | zero => exact z
    | succ i ih =>
      exact conservative (T.f_exact i) (s.charge i)
        (by linarith [s.small i]) (s.strict i) _ (ih.of_iso (T.conn i X))
  exact (IsZero.iff_id_eq_zero X).mpr
    (m.detect (fun i _ _ _ => (h i).eq_of_tgt _ _) _ (fun i => (h i).eq_of_src _ _))

variable {s : Steps T} {p : ℝ} {X Y : C}

lemma High.iso (h : s.High p X) (e : X ≅ Y) : s.High p Y := by
  intro W l f
  rw [← cancel_epi e.hom, comp_zero]
  exact h l _

lemma Low.iso (h : s.Low p X) (e : X ≅ Y) : s.Low p Y :=
  fun i => (s.P i).low_iso (h i) ((T.r i).mapIso e)

lemma Low.mono (h : s.Low p X) {q : ℝ} (pq : p ≤ q) : s.Low q X :=
  fun i => (s.P i).low_mono (h i) (by linarith)

lemma low_susp (s : Steps T) (e : C.susp X Y) :
    s.Low (p+1) Y ↔ s.Low p X := by
  unfold Low
  apply forall_congr'
  intro i
  rw [show p+1+s.ε i = p+s.ε i+1 by ring]
  exact (s.P i).low_susp (e.map (T.r_exact i))

lemma high_susp (s : Steps T) (e : C.susp X Y) :
    s.High (p+1) Y ↔ s.High p X := by
  constructor
  · intro h W l
    obtain ⟨_, d⟩ := C.exists_susp W
    exact (e.hom_zero d).mp (h ((s.low_susp d).mpr l))
  · intro h W l
    obtain ⟨_, d⟩ := C.exists_loop W
    exact (e.hom_zero d).mpr (h ((s.low_susp d).mp l))

lemma bounded (s : Steps T) (a : AscentAPI) (m : T.Milnor) (X : C) :
    ∃ p q, s.High p X ∧ s.Low q X := by
  obtain ⟨l, r, hl, hr⟩ := (s.P 0).bounded (T.atObj 0 X)
  have he := s.small 0
  refine ⟨l - s.ε 0, r + s.ε 0, ?_, ?_⟩
  · obtain ⟨w, h⟩ := s.glue a m (l - s.ε 0) X
    have z : IsZero w.B := by
      apply s.det m
      refine (s.P 0).isZero ?_ (h.low 0)
      have v := (s.P 0).high_right (w.tri.ext.map (T.r_exact 0)) hl (h.phase 0) (by linarith)
      exact (s.P 0).high_mono v (by linarith)
    obtain ⟨e⟩ := w.tri.ext.iso₁ z
    exact (h.high m).iso e
  · obtain ⟨w, h⟩ := s.glue a m (r + s.ε 0) X
    have z : IsZero w.A := by
      apply s.det m
      refine (s.P 0).isZero (h.phase 0) ?_
      have v := (s.P 0).low_left (w.tri.ext.map (T.r_exact 0)) hr (h.low 0) (by linarith)
      exact (s.P 0).low_mono v (by linarith)
    obtain ⟨e⟩ := w.tri.ext.iso₂ z
    exact h.low.iso e.symm

def cuts (s : Steps T) (a : AscentAPI) (m : T.Milnor) : Cuts C where
  High := s.High
  Low := s.Low
  high_iso := High.iso
  low_iso := Low.iso
  high_susp := s.high_susp
  low_susp := s.low_susp
  orth h l := h l
  high_mono h le _ l := h (l.mono le)
  low_mono h le := h.mono le
  exists_cut p X := by
    obtain ⟨w, h⟩ := s.glue a m p X
    exact ⟨w.A, w.B, h.high m, h.low, w.tri.ext⟩
  bounded := s.bounded a m

lemma Cut.iso (a : AscentAPI) (m : T.Milnor)
    {w : Splinter X} (h : s.Cut p w) (hx : s.High p X) :
    Nonempty (w.A ≅ X) := by
  have t : (s.cuts a m).IsCut p w.A X w.B := ⟨h.high m, h.low, w.tri.ext⟩
  exact w.tri.ext.iso₁ (t.high_iff.mp hx)

lemma High.phase (a : AscentAPI) (m : T.Milnor) (hx : s.High p X) (i : ℕ) :
    (s.P i).High (p - s.ε i) (T.atObj i X) := by
  obtain ⟨w, h⟩ := s.glue a m p X
  obtain ⟨e⟩ := h.iso a m hx
  exact (s.P i).high_iso (h.phase i) ((T.r i).mapIso e)

end OAI.NumberTheory.Langlands.Probe.Steps
