module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PodiumPicture
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PictureRaw
import OAI.NumberTheory.Langlands.Price.ProfileMap
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Complete

/-! Slot apex and readout after reflection from an auxiliary venue. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium

open DG Lab _root_.CategoryTheory Filter Topology

/-- Carry one apex along F, then reflect back through a display. -/
lemma aim {A B E : DGCat.{0}} [Stable A] [Stable B] [Stable E]
    {P : Price A.triCat} {Q : Price B.triCat} {H : Price E.triCat}
    {X Y : Diag seq A} {u : X ⟶ Y} {X' : Diag seq B}
    {F : Enh A E} {D : Enh B E}
    (m : P.MapBounded H F.h) (d : Q.Display H D.h)
    (c : H.Complete) (b : Q.Complete)
    (i : F.comp X ≅ D.comp X') (s : P.SRC u) :
    Q.StrongSeq X' ∧
      ∀ Y' (v : X' ⟶ Y'), seq.IsColim v →
        Nonempty (F.ob (Y.ob 0) ≅ D.ob (Y'.ob 0)) := by
  have t : H.SRC (i.inv ≫ (F.post seq).h.map u) :=
    (s.comp m).iso i (Iso.refl _) (by simp)
  have strong := d.strongSeq_comp.mp t.strong
  refine ⟨strong, fun Y' v hv => ?_⟩
  have s' := (strong.src_iff b.directComplete).mpr hv
  obtain ⟨e,-⟩ := (t.isColim c.directComplete).uniq
    ((s'.comp d.mapBounded).isColim c.directComplete)
  exact ⟨isoV e 0⟩

section

variable {A B : TriCat.{0}} {P : Price A} {Q : Price B} {F : A ⥤ B}
    {d : ℕ} {a ε e : ℝ}

lemma fw_ge (h : P.FixedWidth Q F d a ε e) {X} {p} (g : P.Ge p X) :
    Q.Ge p (F.obj X) := fun _ b => h.high (g b)

lemma fw_map (h : P.FixedWidth Q F d a ε e) : P.MapBounded Q F := by
  refine ⟨⟨|ε|, ?_, ?_⟩, ⟨_, h.mass⟩⟩
  · intro p X g q b
    exact fw_ge h g (by linarith [abs_nonneg ε])
  · intro p X l
    exact Q.low_mono (h.low l) (add_le_add le_rfl (le_abs_self _))

lemma fw_width {K : Key} {y : ℝ}
    (h : ∀ r, a / y ≤ r → P.FixedWidth Q F K.d a
      (K.bound r * (a/y)^K.γ) (K.bound r * (a/y))) (X : A) :
    Width K a y (P.fare X) (Q.fare (F.obj X)) where
  ge p := by
    rw [Price.fare_ge, Price.fare_ge]
    exact fw_ge (h _ le_rfl)
  low r hr p := by
    rw [Price.fare_low, Price.fare_low]
    exact fun l => (h r hr).low l
  charge r hr := by rw [Complex.ofReal_pow]; exact (h r hr).charge X
  mass r hr := (h r hr).mass X

end

namespace Picture

variable {C : DGCat.{0}} [Stable C] {I : Type} {l : Filter I}
  {V : Podium} {P : Picture V C I} {K : Key} {vol : ℝ}
  {G : Enh C V.C} {f : Hear C} {X : Diag seq C} {inp : ℂ → Fare}

lemma Flash.read {q : V.Slot} (qs : q.Sound K) (z : ℂ) (hz : 0 < z.im)
    (h : P.Flash l K G q z)
    {Y} {u : P.seed.comp X ⟶ Y}
    (s : ∀ w : ℂ, 0 < w.im → (P.price w).SRC u ∧
      (P.price w).fare (Y.ob 0) = vol • inp w) :
    (q.price z).StrongSeq (q.eval.comp (G.comp X)) ∧
    ∀ T (v : q.eval.comp (G.comp X) ⟶ T), seq.IsColim v →
      (Tendsto (fun i => (q.price z).fare (q.eval.ob (P.rep (Y.ob 0) i))) l
        (𝓝 ((q.price z).fare (T.ob 0))) ∧
       (z = Complex.I →
          Tendsto (fun i => q.bill (q.eval.ob (P.rep (Y.ob 0) i))) l
            (𝓝 (q.bill (T.ob 0))))) ∧
      Width K q.a z.im (vol • inp (K.source q.a q.b z)) ((q.price z).fare (T.ob 0)) := by
  obtain ⟨E,_,H,F,D,c,d,e,fw,r⟩ := h
  have sw := s (K.source q.a q.b z) (by rwa [Key.im_source])
  have sq : Nonempty (F.comp (P.seed.comp X) ≅ D.comp (q.eval.comp (G.comp X))) := by
    rw [← F.comp_assoc, ← D.comp_assoc, ← (D.comp q.eval).comp_assoc]
    simp only [← DMap.mk_comp] at e
    exact ⟨(X.pre E).h.mapIso (DMap.mk_eq.mp e).some⟩
  obtain ⟨strong,i⟩ := aim (fw_map (fw _ le_rfl)) d c (qs.complete z hz) sq.some sw.1
  refine ⟨strong, fun T v t => ⟨r _ _ (i T v t).some, ?_⟩⟩
  have val : H.fare (F.ob (Y.ob 0)) = (q.price z).fare (T.ob 0) :=
    fare_eq_of_r fun p => (H.r_iso p (i T v t).some).trans (d.r p _)
  rw [← sw.2, ← val]
  exact fw_width fw _

public lemma Clear.readout (h : P.Clear l K vol G f) (hv : 0 < vol)
    (real : Realizes f X inp) :
    ∃ w, Readout l K vol inp w (G.comp X) := by
  obtain ⟨Y,u,s⟩ := h.apex hv real
  refine ⟨P.rep (Y.ob 0), fun q qs => ?_⟩
  have r (z : ℂ) (hz : 0 < z.im) := Flash.read qs z hz (h.flash q qs z hz) s
  have i : 0 < Complex.I.im := by simp
  have dc := (qs.complete _ i).directComplete
  obtain ⟨T,v,a⟩ := (r _ i).1.exists_src dc
  have t (z : ℂ) (hz : 0 < z.im) := (r z hz).2 T v (a.isColim dc)
  exact ⟨T,v,a, fun z hz => (t z hz).1.1, (t _ i).1.2 rfl, fun z hz => (t z hz).2⟩

end Picture
end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
