module

public import OAI.NumberTheory.Langlands.LatticeModifications.Universal
public import OAI.NumberTheory.Langlands.LatticeModifications.GD
public import OAI.NumberTheory.Langlands.LatticeModifications.Transport
public import OAI.NumberTheory.Langlands.LatticeModifications.FrobGauge
import OAI.NumberTheory.Langlands.LatticeModifications.AtlasStandard
import OAI.NumberTheory.Langlands.LatticeModifications.LatPerfect

/-!
# Motion on the atlas

The action of a high-precision isomorphism jet on a point of `uAtlas`.
-/

public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uAtlas
open AG Space isoJet

variable {n : ℕ} {E : Type}

/-- Precision needed to move along a word. -/
@[expose] def Room (w : List (Step n E)) (l u : ℕ∞) : Prop :=
  l + w.length + w.length ≤ u

lemma Room.mono {w : List (Step n E)} {l l' u u'} (h : Room w l u)
    (hl : l' ≤ l) (hu : u ≤ u') : Room w l' u' :=
  (add_le_add_left (add_le_add_left hl _) _).trans (le_trans h hu)

lemma Room.le {w : List (Step n E)} {l u} (h : Room w l u) : l ≤ u :=
  le_self_add.trans (le_self_add.trans h)

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  [Finite E] {σ : E ≃ E} {w : List (Step n E)} {l u : ℕ∞}
  {A B : CommAlgCat.{0} k} (h : Room w l u)
  (j : isoJet p k n E u A) (x : uAtlas p k σ w l A)
  (e : (src ..).app j = x.base)

include e
omit [Finite E] in
lemma src_link :
    (src ..).app ((F p k n u 1 σ).app j) = x.path.src := by
  rw [x.src, ← Space.comp_app, F_src, Space.comp_app, e]

include h

omit [Finite E] in
lemma live :
    CanTransport ((F p k n u 1 σ).app j) x.path :=
  canTransport (src_link j x e) (by
    simpa [Room] using h.mono (show 0 ≤ l from bot_le) le_rfl)

omit [Finite E] in
lemma liveEnd :
    CanShift l ((F p k n u 1 σ).app j) x.path.tgt :=
  canShift_tgt (src_link j x e) h

/-- End jet from the old end lattice to the new one. -/
@[expose] def exitJet : isoJet p k n E l A :=
  shift l ((F p k n u 1 σ).app j) x.path.tgt (liveEnd h j x e)

omit [Finite E] in
lemma back_link :
    (tgt ..).app ((reverse ..).app ((lower h.le).app j)) =
      (src ..).app x.clutch := by
  rw [tgt_reverse_app, src_lower_app, e, x.start]; rfl

lemma end_link :
    (tgt ..).app (follow ((reverse ..).app ((lower h.le).app j)) x.clutch
      (back_link h j x e)) = (src ..).app (exitJet h j x e) := by
  rw [tgt_follow, x.finish, exitJet, src_shift]

/-- Action on points. -/
@[expose] def move : uAtlas p k σ w l A where
  base := (tgt ..).app j
  path := transport _ x.path (live h j x e)
  clutch := follow (follow _ x.clutch (back_link h j x e)) (exitJet h j x e) (end_link h j x e)
  src := (transport_src_of _ (src_link j x e)).trans
    (by rw [← Space.comp_app, F_tgt]; rfl)
  start := by rw [src_follow, src_follow, src_reverse_app, tgt_lower_app]; rfl
  finish := by rw [tgt_follow, exitJet, tgt_shift, transport_tgt]

lemma base_move : (move h j x e).base = (tgt ..).app j := rfl

lemma path_move : (move h j x e).path = transport _ _ (live h j x e) := rfl

lemma clutch_move : (move h j x e).clutch =
    follow (follow _ _ (back_link h j x e)) _ (end_link h j x e) := rfl

lemma src_exitJet : (src ..).app (exitJet h j x e) = x.path.tgt := src_shift ..

lemma tgt_exitJet : (tgt ..).app (exitJet h j x e) = (move h j x e).path.tgt :=
  tgt_shift ..

lemma map_exitJet (φ : A ⟶ B) :
    (isoJet ..).map φ (exitJet h j x e) =
      exitJet h ((isoJet ..).map φ j) ((uAtlas ..).map φ x)
        (by rw [Hom.naturality, e]; rfl) := by
  simp only [exitJet, map_shift, Hom.naturality, returnLeg.map_path, chain.map_tgt]

lemma map_move (φ : A ⟶ B) :
    (uAtlas ..).map φ (move h j x e) =
      move h ((isoJet ..).map φ j) ((uAtlas ..).map φ x)
        (by rw [Hom.naturality, e]; rfl) := by
  apply returnLeg.ext
  · rw [returnLeg.map_base, base_move, base_move, Hom.naturality]
  · simp only [returnLeg.map_path, path_move, Hom.naturality, map_transport]
  · simp only [returnLeg.map_clutch, clutch_move, map_follow, map_exitJet, Hom.naturality]

variable {j} {N M : latSpace p k n E A} {a b : ghostGauge p k n E A}

lemma path_move_ofGauge (hj : j = ofGauge u N a) :
    (move h j x e).path =
      (chain.ghostAc ..).act ((ghostGauge.F p k n 1 σ).app a) x.path := by
  subst j
  simp only [path_move, F_ofGauge, transport_ofGauge]

lemma exitJet_ofGauge (hj : j = ofGauge u N a) :
    exitJet h j x e =
      ofGauge l x.path.tgt ((ghostGauge.F p k n 1 σ).app a) := by
  subst j
  simp only [exitJet, F_ofGauge, shift_ofGauge]

lemma clutch_move_ofGauge (hj : j = ofGauge u N a) (hb : x.clutch = ofGauge l M b) :
    (move h j x e).clutch =
      ofGauge l ((tgt ..).app j)
        (((ghostGauge.F p k n 1 σ).app a * b) * a⁻¹) := by
  subst j
  simp only [clutch_move, hb, exitJet_ofGauge h x e rfl, lower_ofGauge, reverse_ofGauge,
    follow_ofGauge, tgt_ofGauge, mul_assoc]

omit e in
lemma move_refl (L : latSpace p k n E A) (e₀) :
    move h ((isoJet.refl ..).app L) x e₀ = x := by
  have ej : (isoJet.refl ..).app L = ofGauge u L 1 := (ofGauge_one ..).symm
  apply returnLeg.ext
  · rw [base_move, tgt_refl_app]
    exact (src_refl_app _).symm.trans e₀
  · rw [path_move_ofGauge _ _ _ ej, (ghostGauge.isHom_F ..).one, Gr.Ac.one_act]
  · have er :
        (reverse ..).app ((lower h.le).app ((isoJet.refl ..).app L)) = (isoJet.refl ..).app L := by
      rw [ej, lower_ofGauge, reverse_ofGauge, Gr.Ac.one_act, inv_one, ofGauge_one]
    simp only [clutch_move, exitJet_ofGauge h x e₀ ej, (ghostGauge.isHom_F ..).one,
      ofGauge_one, er, refl_follow, follow_refl]

variable (j)

private lemma move_follow_aux (k' : isoJet p k n E u A)
    (ek : (tgt ..).app j = (src ..).app k') (ee ec)
    {N' : latSpace p k n E A} {a'}
    (hj : j = ofGauge u N a) (hk : k' = ofGauge u N' a') (hb : x.clutch = ofGauge l M b) :
    move h (follow j k' ek) x ee = move h k' (move h j x e) ec := by
  have hf : follow j k' ek = ofGauge u N (a' * a) := by
    subst j; subst k'; simp
  apply returnLeg.ext
  · rw [base_move,base_move,tgt_follow]
  · rw [path_move_ofGauge _ _ _ hf, path_move_ofGauge _ _ _ hk, path_move_ofGauge _ _ _ hj,
      (ghostGauge.isHom_F ..).mul, Gr.Ac.mul_act]
  · rw [clutch_move_ofGauge _ _ _ hf hb, clutch_move_ofGauge _ _ _ hk
      (clutch_move_ofGauge _ _ _ hj hb), tgt_follow, (ghostGauge.isHom_F ..).mul]
    simp only [mul_inv_rev, mul_assoc]

lemma move_follow (k' : isoJet p k n E u A)
    (ek : (tgt ..).app j = (src ..).app k') (ee ec) :
    move h (follow j k' ek) x ee = move h k' (move h j x e) ec := by
  refine ZariskiSep.eq_of_locEq ((((locally_gauge j).and (locally_gauge k')).and
    (locally_gauge x.clutch)).mono ?_)
  rintro B φ ⟨⟨⟨N,a,hj⟩,⟨N',a',hk⟩⟩,⟨M,b,hb⟩⟩
  simp only [map_move, map_follow]
  exact move_follow_aux _ _ _ _ _ _ _ _ hj.symm hk.symm hb.symm

variable {l' u' : ℕ∞}
  (h' : Room w l' u') (hl : l' ≤ l) (hu : u' ≤ u)

private lemma lower_aux (hj : j = ofGauge u N a)
    (hb : x.clutch = ofGauge l M b) (e') :
    (returnLeg.lower _ _ _ hl).app (move h j x e) =
      move h' ((lower hu).app j) ((returnLeg.lower _ _ _ hl).app x) e' := by
  have hj' : (lower hu).app j = ofGauge u' N a := by rw [hj, lower_ofGauge]
  have hb' : ((returnLeg.lower _ _ _ hl).app x).clutch = ofGauge l' M b := by
    change (lower hl).app x.clutch = _
    rw [hb, lower_ofGauge]
  apply returnLeg.ext
  · exact (tgt_lower_app _ _).symm
  · change (move h j x e).path = _
    rw [path_move_ofGauge _ _ _ hj, path_move_ofGauge _ _ _ hj']
    rfl
  · change (lower hl).app (move h j x e).clutch = _
    rw [clutch_move_ofGauge _ _ _ hj hb, clutch_move_ofGauge _ _ _ hj' hb',
      tgt_lower_app, lower_ofGauge]

lemma lower_move (e') :
    (returnLeg.lower _ _ _ hl).app (move h j x e) =
      move h' ((lower hu).app j) ((returnLeg.lower _ _ _ hl).app x) e' := by
  refine ZariskiSep.eq_of_locEq (((locally_gauge j).and (locally_gauge x.clutch)).mono ?_)
  rintro B φ ⟨⟨N,a,hj⟩,⟨M,b,hb⟩⟩
  simp only [map_move, ← Hom.naturality]
  exact lower_aux _ _ _ _ _ _ _ hj.symm hb.symm _

end OAI.NumberTheory.Langlands.LatticeModifications.uAtlas
