module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Flash
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.DG.Whisk
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.FlashCone
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pinion.Scan
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Clutch
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Lighting a pinion
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

namespace Flash

variable {X : Dial} (L : Flash X)

lemma ray_natural {v w} (i : v ⟶ w) :
    L.lamp.h.map i ≫ L.ray w = L.ray v ≫ L.dress.h.map (L.U.h.map i) := by
  have a := (atV_nat L.lead i)
  have b := (atV_nat L.run i)
  rw [DGCat.Obj.comp_h_map] at a
  unfold ray
  rw [← Category.assoc, a, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, b]

theorem process : ∃ G, L.Processed G := by
  let α := L.lead ≫ postMap L.dress L.run
  obtain ⟨g,f,t⟩ := (X.C ⇉ X.C).triCat.cone α
  refine ⟨DMap.mk g, fun v => ?_⟩
  have h : X.C.triCat.tri (atV α v) (atV f v) :=
    (vert X.C (K := X.C.bar) v).exact t
  unfold α at h
  rw [atV_comp, atV_postMap] at h
  let j := (DMap.objMk g v).symm
  exact ⟨atV f v ≫ j.hom, h.of_iso (.refl _) (.refl _) j
    (by simp only [Iso.refl_hom,Category.comp_id, Category.id_comp]; rfl)
    (by simp)⟩


variable {L} {G : X.C ⟶ X.C} {m : Meter} {a b r : ℝ}

lemma Processed.valid (p : L.Processed G) (h : L.Funded m a b r) :
    (L.pinion G).Valid m a b where
  source := h.lamp
  target := h.clutch.dress h.dress (fun _ => ⟨DMap.objMk ..⟩)
  triangle v := by
    obtain ⟨f,t⟩ := p v
    refine ⟨f,t.of_iso (DMap.objMk L.lamp v).symm (.refl _) (.refl _) ?_ ?_⟩
    · simp [pinion]
    · exact (Category.comp_id f).trans (Category.id_comp f).symm

lemma Funded.scans (h : L.Funded m a b r) (G) :
    (L.pinion G).Scans L.beta r := by
  apply Pinion.scans_of_factor h.dress
  intro v
  let i := (DMap.hMk L.dress).symm
  refine ⟨i.app _, (DMap.objMk L.lamp v).hom ≫ atV L.lead v ≫ (i.app _).hom, ?_⟩
  simp only [pinion, ray, Category.assoc]
  have n :
      L.dress.h.map (atV L.run v) ≫ (i.app _).hom =
      (i.app _).hom ≫ (DMap.mk L.dress).h.map (L.beta.app v) :=
    i.hom.naturality (atV L.run v)
  rw [n]
  rfl


variable {d : ℕ} {s : Sonar d X} {W : Ac.{0}} [Abel W] [Measured W]
    {H : AF s.C.triCat.ac W} {ε : ℝ} {v : X.C.Obj} {x : ℚ}

lemma Lit.ker (h : L.Lit s H ε v x) :
    s.base.P.Icc 0 0 ((s.listenAt x).obj (L.lamp.ob v)) ∧
    s.base.P.Icc 0 0 ((s.listenAt x).obj (L.dress.ob (L.U.ob v))) ∧
    (len W).sb (s.bill H x (L.ray v)).ker ≤
      (ε/2) * len W (H (s.C.triCat.pack ((s.listenAt x).obj (L.lamp.ob v)))) := by
  obtain ⟨w,i,u,a,b,k⟩ := h
  have ex := s.see.exact.comp (Probe.eval_exact _ _ _ (Probe.pt x))
  refine ⟨u _ (L.lamp.exact.comp ex) a,
    u _ (L.U.exact.comp (L.dress.exact.comp ex)) b,
    le_trans ((len W).sb_mono ?_) k⟩
  rw [L.ray_natural]
  unfold Sonar.bill
  rw [Functor.map_comp]
  exact le_trans (Mor.ker_le_seq _ (s.bill H x (L.dress.h.map (L.U.h.map i))))
    (by unfold Sonar.bill; rw [← AF.map_seq]; exact le_rfl)


lemma Processed.hit (p : L.Processed G) (read : s.base.P.Zeroth H)
    (h : L.Lit s H ε v x) :
    (L.pinion G).Hit s ε v x := by
  obtain ⟨f,t⟩ := p v
  have ex : TriCat.Exact (C := X.C.triCat) (D := s.C.triCat) (s.listenAt x) :=
    s.see.exact.comp (Probe.eval_exact ..)
  obtain ⟨a,b,k⟩ := h.ker
  refine (cone_defect read (ex t) a b).trans
    ((mul_le_mul_of_nonneg_left k (by norm_num)).trans (le_of_eq ?_))
  let i := (s.listenAt x).mapIso (DMap.objMk L.lamp v)
  rw [len_of_positive read a, ← s.base.P.mass_iso i, ← mul_assoc, mul_div_cancel₀ _ (by norm_num)]
  rfl

end Flash

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
