module

public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Compose
import OAI.NumberTheory.Langlands.LatticeModifications.FrameGhost
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect
import OAI.NumberTheory.Langlands.AG.PerfectLocal.Equal

/-! # Laws of iso-jets from gauges -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {l m : ℕ∞} {A B : CommAlgCat.{0} k} [Finite E] {T : Space k}

variable (L : latSpace p k n E A) (a : ghostGauge p k n E A)

lemma checkGauge [ZariskiSep T]
    (f g : ∀ {B : CommAlgCat.{0} k}, latSpace p k n E B → ghostGauge p k n E B → T B)
    (nf : ∀ {B C} (φ : B ⟶ C) x y,
      T.map φ (f x y) = f ((latSpace ..).map φ x) ((ghostGauge ..).map φ y))
    (ng : ∀ {B C} (φ : B ⟶ C) x y,
      T.map φ (g x y) = g ((latSpace ..).map φ x) ((ghostGauge ..).map φ y))
    (h : ∀ (B : CommAlgCat.{0} k) [PerfectRing B p] (x : Lats p n E B) y,
      f x.pt (ghostGauge.pt y) = g x.pt (ghostGauge.pt y)) :
    f L a = g L a := by
  refine PerfectLocal.check p (X := latSpace p k n E ×ₛ ghostGauge p k n E)
    (L,a) (fun z => f z.1 z.2) (fun z => g z.1 z.2)
    (fun _ _ => nf ..) (fun _ _ => ng ..) ?_
  rintro B _ ⟨x,y⟩
  obtain ⟨x,rfl⟩ := Lats.pt_bijective.surjective x
  obtain ⟨y,rfl⟩ := ghostGauge.pt_bijective.surjective y
  exact h B x y


@[simp] lemma src_ofGauge :
    (src ..).app (ofGauge l L a) = L := by
  refine checkGauge L a (fun L a => (src ..).app (ofGauge l L a))
    (fun L _ => L) ?_ ?_ ?_
  · intros; rw [← Hom.naturality, map_ofGauge]
  · intros; rfl
  · intros; simp

@[simp] lemma tgt_ofGauge :
    (tgt ..).app (ofGauge l L a) = (latSpace.ghostAc ..).act a L := by
  refine checkGauge L a (fun L a => (tgt ..).app (ofGauge l L a))
    (fun L a => (latSpace.ghostAc ..).act a L) ?_ ?_ ?_
  · intros; rw [← Hom.naturality, map_ofGauge]
  · intros; rw [Gr.Ac.natural]
  · intros; simp [latSpace.ghost_pt]

@[simp] lemma lower_ofGauge (h : m ≤ l) :
    (lower h).app (ofGauge l L a) = ofGauge m L a := by
  refine checkGauge L a (fun L a => (lower h).app (ofGauge l L a))
    (fun L a => ofGauge m L a) ?_ ?_ ?_
  · intros; rw [← Hom.naturality, map_ofGauge]
  · intros; rw [map_ofGauge]
  · intros; simp

@[simp] lemma reverse_ofGauge :
    (reverse ..).app (ofGauge l L a) = ofGauge l ((latSpace.ghostAc ..).act a L) a⁻¹ := by
  refine checkGauge L a (fun L a => (reverse ..).app (ofGauge l L a))
    (fun L a => ofGauge l ((latSpace.ghostAc ..).act a L) a⁻¹) ?_ ?_ ?_
  · intros; rw [← Hom.naturality, map_ofGauge]
  · intros; rw [map_ofGauge, Gr.Ac.natural, Gr.base_inv]
  · intros; rw [ofGauge_pt, reverse_pt, latSpace.ghost_pt, ← map_inv, ofGauge_pt]


@[simp] lemma ofGauge_one :
    ofGauge l L 1 = (refl ..).app L := by
  refine checkGauge L (1 : ghostGauge p k n E A)
    (fun L _ => ofGauge l L 1) (fun L _ => (refl ..).app L) ?_ ?_ ?_
  · intros; rw [map_ofGauge, Gr.base_one]
  · intros; rw [← Hom.naturality]
  · intro B _ M _
    rw [← map_one (ghostGauge.pt (A := B) (p := p) (n := n) (E := E)), ofGauge_pt, refl_pt]

private lemma follow_ofGauge_aux (b) :
    follow (ofGauge l L a) (ofGauge l ((latSpace.ghostAc ..).act a L) b) (by simp)
      = ofGauge l L (b*a) := by
  refine PerfectLocal.check p (X := latSpace p k n E ×ₛ
    ghostGauge p k n E ×ₛ ghostGauge p k n E) (L,a,b)
    (fun x => follow (ofGauge l x.1 x.2.1)
      (ofGauge l ((latSpace.ghostAc ..).act x.2.1 x.1) x.2.2) (by simp))
    (fun x => ofGauge l x.1 (x.2.2*x.2.1)) ?_ ?_ ?_
  · intros
    simp only [map_follow, map_ofGauge, Gr.Ac.natural]; rfl
  · intros; rw [map_ofGauge, Gr.base_mul]; rfl
  · rintro B _ ⟨M,a,b⟩
    obtain ⟨M,rfl⟩ := Lats.pt_bijective.surjective M
    obtain ⟨a,rfl⟩ := ghostGauge.pt_bijective.surjective a
    obtain ⟨b,rfl⟩ := ghostGauge.pt_bijective.surjective b
    simp only [latSpace.ghost_pt, ← map_mul, ofGauge_pt, follow_pt]


@[simp] lemma follow_ofGauge (M b e) :
    follow (ofGauge l L a) (ofGauge l M b) e = ofGauge l L (b*a) := by
  have h : (latSpace.ghostAc ..).act a L = M := by simpa using e
  subst M
  exact follow_ofGauge_aux ..

/-- Every iso-jet comes locally from a gauge. -/
lemma locally_gauge (x : isoJet p k n E l A) :
    ZLocal A (fun φ => ∃ L a, ofGauge l L a = (isoJet ..).map φ x) :=
  (fromGauge_surj x).mono fun _ ⟨_,e⟩ => ⟨_,_,e⟩

lemma locally_gauge_src (x : isoJet p k n E l A) (e : (src ..).app x = L) :
    ZLocal A (fun φ =>
      ∃ a, ofGauge l ((latSpace ..).map φ L) a = (isoJet ..).map φ x) := by
  refine (locally_gauge x).mono ?_
  rintro _ φ ⟨M,a,h⟩
  rw [← e, ← Hom.naturality, ← h, src_ofGauge]
  exact ⟨a, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
