module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Passage.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Aragon
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.QuayGood

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Opal

open _root_.CategoryTheory AG Space Ordnance

variable {R : Roster} {S : Shape R} {A B : Ordnance S}
    {σ τ : Type} [Finite σ] [Finite τ] {d : Dial S σ} {w : Dial S τ}
    {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    {e : ℕ+} {X : (A.usingLabels B.D).Rig} {Y : B.Rig}

open Filter

theorem Zoom.passage [Aragon S] (z : Zoom A B e)
    (b : B.Body) (X : (A.usingLabels B.D).Rig) :
    ∀ᶠ Y : B.Rig in atTop, Nonempty (Passage e X Y) := by
  obtain ⟨V,⟨g⟩⟩ := Aragon.marshal z.labels X.cell
  let p : Passage e X (V.rig X.r) :=
    ⟨g.relay,g.ram,by
      change g.m.layer.Reads X.r X.r
      intro L _ x d
      rw [g.identity]
      rfl⟩
  filter_upwards [eventually_ge_atTop (V.rig X.r)] with Y le
  obtain ⟨i⟩ := le
  exact ⟨p.post b i⟩

def transit (A B : Ordnance S) (e : ℕ+) (d : Dial S σ) (w : Dial S τ)
    (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) :
    Freight ((A.usingLabels B.D).alcove d) (B.alcove w) (chord A B e f) where
  ships {X Y _ _} i := ∃ p : Passage e X Y, p.fee = i.map.fee

variable [PlateauAPI R]
    (a : (A.usingLabels B.D).Body) (b : B.Body) (inc : d.Includes w f)

lemma Passage.ships (p : Passage e X Y) (x : ((A.usingLabels B.D).alcove d).shelf.Active X)
    (y : (B.alcove w).shelf.Active Y) :
    (transit A B e d w f).ships (p.leg a b inc x y) :=
  ⟨p,rfl⟩

include a b inc

lemma transit_ship {x : ((A.usingLabels B.D).alcove d).shelf.Active X}
    {y : (B.alcove w).shelf.Active Y} {i : Freighter (chord A B e f) x y}
    (h : (transit A B e d w f).ships i) :
    ∃ p : Passage e X Y, i = p.leg a b inc x y := by
  obtain ⟨p,h⟩ := h
  exact ⟨p,Quote.Leg.same h.symm⟩

lemma transit_good [Aragon S] [LandAPI S] [ChartedAPI R.k] [ScanAPI R] (z : Zoom A B e) :
    (transit A B e d w f).Good where
  launch {X} x := (z.passage b X).mono fun _ ⟨p⟩ y => ⟨_,p.ships a b inc x y⟩
  unique := by
    rintro _ _ _ _ _ _ ⟨p,h⟩ ⟨q,k⟩
    rw [p.unique b q] at h
    exact Quote.Leg.same (h.symm.trans k)
  pre := by
    rintro _ _ _ _ _ _ _ _ h ⟨p,k⟩
    obtain ⟨i,l⟩ := Freight.local_arr h
    refine ⟨p.pre a i,?_⟩
    change p.fee.comp i.transplant.fee = _
    rw [k,l]
    rfl
  post := by
    rintro _ _ _ _ _ _ _ _ ⟨p,k⟩ h
    obtain ⟨i,l⟩ := Freight.local_arr h
    refine ⟨p.post b i,?_⟩
    change i.transplant.fee.comp p.fee = _
    rw [k,l]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal
