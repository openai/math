module

public import OAI.NumberTheory.Langlands.AG.PerfectionLocalization
public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetCore
import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Linear
import OAI.NumberTheory.Langlands.LatticeModifications.Glue
import OAI.NumberTheory.Langlands.LatticeModifications.Transitive

/-! # Iso-jets on perfect affine tests

At positive precision every point comes from a full ghost gauge,
and equality of such is exactly SameJet. Glue isomorphisms of
truncated modules and lift.
-/

public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space LatGlue

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
  {l : ℕ∞} {L M : Lats p n E A} {g g' : Gauge n E (Ghost p A)}

namespace isoJet

lemma src_eq (h : pt l L g = pt l M g') : L = M := by
  have := congrArg (src ..).app h
  rw [src_pt, src_pt] at this
  exact Lats.pt_bijective.injective this

lemma tgt_eq (h : pt l L g = pt l M g') : L.gauge g = M.gauge g' := by
  have := congrArg (tgt ..).app h
  rw [tgt_pt, tgt_pt] at this
  exact Lats.pt_bijective.injective this

private abbrev pull (f : A ⟶ B) := Lats.map (p := p) (n := n) (E := E) f.hom.toRingHom
private abbrev gp (f : A ⟶ B) := Gauge.map (n := n) (E := E) (Ghost.map (p := p) f.hom.toRingHom)



private def gj (l : ℕ∞) (h : L.gauge g = M) (i : E) :
    (L i).Jet l ≃ₗ[JetRing p l A] (M i).Jet l :=
  Lat.gaugeJet l (g i) (congrFun h i)

omit [PerfectRing k p] in
private lemma gj_iff (h : L.gauge g = M) (h' : L.gauge g' = M) :
    (∀ i, gj l h i = gj l h' i) ↔ L.SameJet l g g' :=
  forall_congr' fun i => Lat.gaugeJet_eq_iff (g i) (congrFun h i) (g' i) (congrFun h' i)

omit [PerfectRing k p] in
private lemma pg (h : L.gauge g = M) (f : A ⟶ B) :
    (pull f L).gauge (gp f g) = pull f M :=
  h ▸ (Lats.map_gauge ..).symm

omit [PerfectRing k p] in
private lemma gj_map (h : L.gauge g = M) (f : A ⟶ B) (i : E) (x : (L i).Jet l) :
    gj l (pg h f) i ((L i).jres l f x) = (M i).jres l f (gj l h i x) :=
  Lat.gaugeJet_map (g i) (congrFun h i) _ rfl rfl _ x

lemma same_of_pt_eq (e : pt l L g = pt l L g') : L.SameJet l g g' := by
  let F := onPerfect p k n E l
  have h (q : PrimeSpectrum A) :
      ∃ s ∉ q.asIdeal, (pull (toAway s) L).SameJet l (gp (toAway s) g) (gp (toAway s) g') := by
    change F.raw.toSheafify.app (F.rawEquiv A (Quotient.mk _ (L,g))) =
      F.raw.toSheafify.app (F.rawEquiv A (Quotient.mk _ (L,g'))) at e
    obtain ⟨s,hs,h⟩ := (F.raw.zarEquiv_toSheafify.inj e q).exists_away
    erw [← F.rawEquiv_map, ← F.rawEquiv_map] at h
    exact ⟨s,hs,(Quotient.exact ((F.rawEquiv _).injective h)).2⟩
  obtain ⟨_,_,s,hs,h⟩ := finite_cover h
  refine (gj_iff (tgt_eq e) rfl).mp fun i => LinearEquiv.ext fun x => ?_
  refine hs.jet_module_ext (fun j => ((L.gauge g') i).jres l (toAway (s j)))
    (fun _ => Lat.isBC_jetMap _ _ _) ((L.gauge g' i).rank_jet l).toFiniteProjective ?_
  intro j
  rw [← gj_map, ← gj_map, (gj_iff (pg (tgt_eq e) (toAway (s j)))
    (pg (L := L) (g := g') rfl _)).mpr (h j) i]


lemma pt_eq_iff :
    pt l L g = pt l M g' ↔ L = M ∧ L.SameJet l g g' :=
  ⟨fun e => by cases src_eq e; exact ⟨rfl,same_of_pt_eq e⟩,
   fun h => h.1 ▸ pt_same h.2⟩

section Glue
variable {ι : Type} {s : ι → A} {x : isoJet p k n E l A}

omit [PerfectRing k p] [PerfectRing A p] in
private lemma pull_comp {C : CommAlgCat.{0} k} [PerfectRing C p] (L : Lats p n E A)
    {f : A ⟶ B} {f' : B ⟶ C} {t : A ⟶ C} (h : f ≫ f' = t) :
    pull f' (pull f L) = pull t L :=
  h ▸ funext fun i => (Lat.res_comp f f' (L i)).symm

private lemma glue_jets (hs : Cover s)
    (g : ∀ j, Gauge n E (Ghost p (AwayAlg (s j))))
    (h : ∀ j, (pull (toAway (s j)) L).gauge (g j) = pull (toAway (s j)) M)
    (hx : ∀ j, pt l (pull (toAway (s j)) L) (g j) = (isoJet ..).map (toAway (s j)) x)
    (i : E) :
    ∃ jz : (L i).Jet l ≃ₗ[JetRing p l A] (M i).Jet l, ∀ j y,
      gj l (h j) i ((L i).jres l (toAway (s j)) y) = (M i).jres l (toAway (s j)) (jz y) := by

  refine Cover.jet_equiv
    (fun j => (L i).jres l (toAway (s j))) (fun _ => Lat.isBC_jetMap _ _ _)
    (fun j => (M i).jres l (toAway (s j))) hs
    ((L i).rank_jet l).toFiniteProjective ((M i).rank_jet l).toFiniteProjective
    (fun _ => Lat.isBC_jetMap _ _ _) (fun j => gj l (h j) i) ?_
  intro B _ f j₀ h₀
  have w (j hj) : (pull f L).gauge (gp (liftAway (s j) f hj) (g j)) = pull f M := by
    rw [← pull_comp L (toAway_liftAway (s j) f hj), pg (h j)]
    exact pull_comp M (toAway_liftAway ..)
  have v (j hj) : pt l (pull f L) (gp (liftAway (s j) f hj) (g j)) = (isoJet ..).map f x := by
    rw [← pull_comp L (toAway_liftAway (s j) f hj)]
    erw [← map_pt, hx, ← Space.map_comp, toAway_liftAway]
  refine ⟨_, _, _, _, _, _, gj l (w j₀ h₀) i, (L i).jres l f, (M i).jres l f, ?_⟩
  intro j hj
  let e := toAway_liftAway (s j) f hj
  refine ⟨Lat.jetMap l _ (congrFun (pull_comp L e) i),
    Lat.jetMap l _ (congrFun (pull_comp M e) i),
    Lat.isBC_jetMap _ _ _, Lat.isBC_jetMap _ _ _,
    (L i).jres_comp _ _ _ e _, (M i).jres_comp _ _ _ e _, ?_⟩

  intro x
  have eg := (gj_iff (w j₀ h₀) (w j hj)).mpr (same_of_pt_eq ((v j₀ h₀).trans (v j hj).symm)) i
  rw [eg]
  exact Lat.gaugeJet_map (g j i) (congrFun (h j) i) _ _ _ (congrFun (w j hj) i) x


omit [PerfectRing k p] in
private lemma lift_gj (hl : 0 < l) (i : E)
    (jz : (L i).Jet l ≃ₗ[JetRing p l A] (M i).Jet l) :
    ∃ g, ∃ h : (L i).gauge g = M i, Lat.gaugeJet l g h = jz := by
  obtain ⟨d, hd⟩ := Lat.exists_equiv_jet hl jz
  obtain ⟨a, ha⟩ := (Lat.existsUnique_aut d).exists
  obtain ⟨g,rfl⟩ := MatUnit.aut.surjective a
  have h : (L i).gauge g = M i := Lat.transport_eq d _ ha
  refine ⟨g, h, LinearEquiv.ext fun x => ?_⟩
  obtain ⟨x,rfl⟩ := (L i).jet_surjective l x
  have e : Lat.gaugeEquiv g h x = d x :=
    Subtype.ext ((Lat.gaugeEquiv_val ..).trans (ha x))
  rw [Lat.gaugeJet_jet, e, hd]


private lemma glue (hl : 0 < l) (hs : Cover s)
    (g : ∀ j, Gauge n E (Ghost p (AwayAlg (s j))))
    (h : ∀ j, (pull (toAway (s j)) L).gauge (g j) = pull (toAway (s j)) M)
    (hx : ∀ j, pt l (pull (toAway (s j)) L) (g j) = (isoJet ..).map (toAway (s j)) x) :
    ∃ k, pt l L k = x := by
  choose jz hj using glue_jets hs g h hx
  choose k hk he using fun i => lift_gj hl i (jz i)
  have hK : L.gauge k = M := funext hk
  refine ⟨k, hs.ext fun j => ?_⟩
  rw [map_pt, ← hx]
  refine pt_same ((gj_iff (pg hK (toAway (s j))) (h j)).mp fun i => ?_)
  refine LinearEquiv.toLinearMap_injective ?_
  refine (Lat.isBC_jetMap l _ (show (L i).res (toAway (s j)) = _ from rfl)).ext fun x => ?_
  have e : gj l hK i = jz i := he i
  exact (gj_map hK (toAway (s j)) i x).trans (by rw [e]; exact (hj i j x).symm)

end Glue

lemma away (x : isoJet p k n E l A) (q : PrimeSpectrum A) :
    ∃ s ∉ q.asIdeal, ∃ L g, pt l L g = (isoJet ..).map (toAway s) x := by
  let F := onPerfect p k n E l
  obtain ⟨s,hs,y,hy⟩ := (F.raw.zarEquiv_toSheafify.surj x q).exists_away
  obtain ⟨y,rfl⟩ := (F.rawEquiv _).surjective y
  obtain ⟨⟨L,g⟩,rfl⟩ := Quotient.exists_rep y
  exact ⟨s,hs,L,g,hy⟩

lemma exists_pt_of_src (hl : 0 < l) (x : isoJet p k n E l A)
    (h : (src ..).app x = L.pt) :
    ∃ g, pt l L g = x := by
  obtain ⟨M,hM⟩ := Lats.pt_bijective.surjective ((tgt ..).app x)
  obtain ⟨ι,_,s,hs,e⟩ := finite_cover (away x)
  choose N g eg using e
  have hN j : N j = pull (toAway (s j)) L := by
    have := congrArg (src ..).app (eg j)
    rw [src_pt, Hom.naturality, h, ← Lats.pt_map] at this
    exact Lats.pt_bijective.injective this
  simp only [hN] at eg
  refine glue (M := M) hl hs g (fun j => ?_) eg
  have := congrArg (tgt ..).app (eg j)
  rw [tgt_pt, Hom.naturality, ← hM, ← Lats.pt_map] at this
  exact Lats.pt_bijective.injective this

/-- A positive jet isomorphism on a perfect affine always lifts
to a full ghost gauge. -/
lemma exists_pt (hl : 0 < l) (x : isoJet p k n E l A) :
    ∃ L g, pt l L g = x := by
  obtain ⟨L,hL⟩ := Lats.pt_bijective.surjective ((src ..).app x)
  exact ⟨L, exists_pt_of_src hl x hL.symm⟩

private lemma zero_ext_pt (h : (L.gauge g).pt = (L.gauge g').pt) :
    pt 0 L g = pt 0 L g' := by
  refine pt_same ((gj_iff (Lats.pt_bijective.injective h) rfl).mp fun i =>
    LinearEquiv.ext fun _ => ?_)
  exact (Module.subsingleton (R := JetRing p 0 A) _).elim ..

private lemma zero_ext_aux {x : isoJet p k n E 0 A}
    (hs : (src ..).app (pt 0 L g) = (src ..).app x)
    (ht : (tgt ..).app (pt 0 L g) = (tgt ..).app x) :
    pt 0 L g = x := by
  obtain ⟨_,_,s,H,e⟩ := finite_cover (away x)
  refine H.ext fun j => ?_
  obtain ⟨M,k,h⟩ := e j
  have h₁ := congrArg ((latSpace ..).map (toAway (s j))) hs
  have h₂ := congrArg ((latSpace ..).map (toAway (s j))) ht
  rw [← Hom.naturality, ← Hom.naturality, ← h, map_pt, src_pt, src_pt] at h₁
  rw [← Hom.naturality, ← Hom.naturality, ← h, map_pt, tgt_pt, tgt_pt] at h₂
  rw [map_pt, ← h]
  cases Lats.pt_bijective.injective h₁
  exact zero_ext_pt h₂

lemma zero_ext {x y : isoJet p k n E 0 A}
    (hs : (src ..).app x = (src ..).app y)
    (ht : (tgt ..).app x = (tgt ..).app y) : x = y := by
  obtain ⟨_,_,s,H,e⟩ := finite_cover (away x)
  refine H.ext fun j => ?_
  obtain ⟨M,k,h⟩ := e j
  rw [← h]
  apply zero_ext_aux
  · rw [h, Hom.naturality, Hom.naturality, hs]
  · rw [h, Hom.naturality, Hom.naturality, ht]

end isoJet
end OAI.NumberTheory.Langlands.LatticeModifications
