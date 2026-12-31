module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Digit
public import OAI.NumberTheory.Langlands.LatticeModifications.GD
public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPoints
import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws

/-! # Digits of jet arrows -/

public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E]
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
  {x y z : latSpace p k n E A} {L M : Lats p n E A}
  {g : Gauge n E (Ghost p A)} {l : ℕ∞}

lemma edge_pt (hx : L.pt = x) (hy : M.pt = y) (h : L.gauge g = M) :
    (gd p k n E l).Edge (pt l L g) x y := by
  subst M
  exact ⟨(src_pt ..).trans hx, (tgt_pt ..).trans hy⟩

lemma edge_exists_pt (hx : L.pt = x) (hy : M.pt = y)
    {a} (h : (gd p k n E l).Edge a x y) (hl : 0 < l) :
    ∃ g, L.gauge g = M ∧ pt l L g = a := by
  obtain ⟨g,rfl⟩ := exists_pt_of_src hl a (h.src.trans hx.symm)
  exact ⟨g,Lats.pt_bijective.injective
    ((tgt_pt ..).symm.trans (h.tgt.trans hy.symm)),rfl⟩

variable (p k n) in
abbrev Q (i : E) : QC (latSpace p k n E) :=
  (QC.pull (pi.π _ i)).obj (lat.red p k n)

section One

variable {a b : (gd p k n E 1).arr A} (i : E)

private lemma oneAct_aux (h : (gd p k n E 1).Edge a x y) :
    ∃ f : Lat.resDigit (x i) ≃ₗ[A] Lat.resDigit (y i),
      ∀ {L M : Lats p n E A} (hx : L.pt = x) (hy : M.pt = y) {g}
        (e : L.gauge g = M), pt 1 L g = a →
        f = Lat.resAct (congrFun hx i) (congrFun hy i) (congrFun e i) := by
  obtain ⟨L,hx⟩ := Lats.pt_bijective.surjective x
  obtain ⟨M,hy⟩ := Lats.pt_bijective.surjective y
  obtain ⟨g,e,rfl⟩ := edge_exists_pt hx hy h zero_lt_one
  refine ⟨Lat.resAct (congrFun hx i) (congrFun hy i) (congrFun e i), ?_⟩
  intro L' M' hx' hy' g' e' he
  obtain rfl := Lats.pt_bijective.injective (hx.trans hx'.symm)
  obtain rfl := Lats.pt_bijective.injective (hy.trans hy'.symm)
  exact (Lat.resAct_eq_iff ..).mpr (same_of_pt_eq he.symm i)

def oneAct (h : (gd p k n E 1).Edge a x y) :
    (Q p k n i).obj x ≃ₗ[A] (Q p k n i).obj y :=
  (oneAct_aux i h).choose


lemma oneAct_eq (h : (gd p k n E 1).Edge a x y)
    (hx : L.pt = x) (hy : M.pt = y) (e : L.gauge g = M) (he : pt 1 L g = a) :
    oneAct i h = Lat.resAct (congrFun hx i) (congrFun hy i) (congrFun e i) :=
  (oneAct_aux i h).choose_spec hx hy e he

lemma edge_eq_of_oneAct (h : (gd p k n E 1).Edge a x y)
    (h' : (gd p k n E 1).Edge b x y) (hf : ∀ i, oneAct i h = oneAct i h') : a = b := by
  obtain ⟨L,hx⟩ := Lats.pt_bijective.surjective x
  obtain ⟨M,hy⟩ := Lats.pt_bijective.surjective y
  obtain ⟨g,e,rfl⟩ := edge_exists_pt hx hy h zero_lt_one
  obtain ⟨g',e',rfl⟩ := edge_exists_pt hx hy h' zero_lt_one
  refine pt_same (fun i => ?_)
  specialize hf i
  rw [oneAct_eq i h hx hy e rfl, oneAct_eq i h' hx hy e' rfl] at hf
  exact (Lat.resAct_eq_iff ..).mp hf

lemma exists_oneAct (f : ∀ i, (Q p k n i).obj x ≃ₗ[A] (Q p k n i).obj y) :
    ∃ a, ∃ h : (gd p k n E 1).Edge a x y, ∀ i, oneAct i h = f i := by
  obtain ⟨L,hx⟩ := Lats.pt_bijective.surjective x
  obtain ⟨M,hy⟩ := Lats.pt_bijective.surjective y
  choose g e he using fun i => Lat.exists_resAct (congrFun hx i) (congrFun hy i) (f i)
  have hg : L.gauge g = M := funext e
  exact ⟨_, edge_pt hx hy hg, fun i => (oneAct_eq i _ hx hy hg rfl).trans (he i)⟩

lemma oneAct_comp (h : (gd p k n E 1).Edge a x y)
    (h' : (gd p k n E 1).Edge b y z) (v) :
    oneAct i (h.comp h') v = oneAct i h' (oneAct i h v) := by
  obtain ⟨L,hx⟩ := Lats.pt_bijective.surjective x
  obtain ⟨M,hy⟩ := Lats.pt_bijective.surjective y
  obtain ⟨N,hz⟩ := Lats.pt_bijective.surjective z
  obtain ⟨g,e,rfl⟩ := edge_exists_pt hx hy h zero_lt_one
  obtain ⟨g',e',rfl⟩ := edge_exists_pt hy hz h' zero_lt_one
  have m : L.gauge (g'*g) = N := by rw [Lats.gauge_mul,e,e']
  subst M
  rw [oneAct_eq i (h.comp h') hx hz m (follow_pt ..).symm,
    oneAct_eq i h hx hy rfl rfl, oneAct_eq i h' hy hz e' rfl]
  exact Lat.resAct_mul ..


lemma oneAct_map {x' y' : latSpace p k n E B} {a'}
    (φ : A ⟶ B) (h : (gd p k n E 1).Edge a x y) (h' : (gd p k n E 1).Edge a' x' y')
    (ex : (latSpace p k n E).map φ x = x') (ey : (latSpace p k n E).map φ y = y')
    (ea : (isoJet p k n E 1).map φ a = a') (v) :
    (Q p k n i).map φ ey (oneAct i h v) = oneAct i h' ((Q p k n i).map φ ex v) := by
  subst x'; subst y'; subst a'
  obtain ⟨L,rfl⟩ := Lats.pt_bijective.surjective x
  obtain ⟨M,rfl⟩ := Lats.pt_bijective.surjective y
  obtain ⟨g,e,rfl⟩ := edge_exists_pt rfl rfl h zero_lt_one
  subst M
  rw [oneAct_eq i h rfl rfl (g := g) rfl rfl, oneAct_eq i h' (L.pt_map φ)
    ((L.gauge g).pt_map φ) (Lats.map_gauge ..).symm (map_pt ..).symm]
  exact (Lat.resAct_map ..).symm

instance : PerfectLocal p (gd p k n E l).arr :=
  inferInstanceAs (PerfectLocal p (isoJet p k n E l))

variable (p k n)

@[expose] def eqAct : EQC.OnPerfect p (gd p k n E 1) (Q p k n i) where
  act h := (oneAct i h).toLinearMap
  bij h := (oneAct i h).bijective
  comp h h' m := (oneAct_comp i h h' m).symm
  map_act := oneAct_map i

abbrev eqQ : EQC (gd p k n E 1) := (eqAct p k n i).extend

variable {p k n}

lemma eqQ_act (h : (gd p k n E 1).Edge a x y) :
    (eqQ p k n i).act h = (oneAct i h).toLinearMap :=
  (eqAct p k n i).extend_act h

end One

section Higher

variable {r : ℕ}

/-- Single-step truncation. -/
abbrev step : isoJet p k n E (r+1) ⟶ isoJet p k n E r :=
  lower le_self_add

variable {a b : isoJet p k n E (r+1) A}

abbrev Ker (a : isoJet p k n E (r+1) A) (x : latSpace p k n E A) :=
  step.app a = (refl ..).app x

lemma ker_pt (hx : L.pt = x) (s : L.SameJet r g 1) :
    Ker (pt (r+1) L g) x := by
  subst x
  rw [Ker,step,lower_pt,refl_pt]
  exact pt_same s

lemma ker_exists_pt (hx : L.pt = x) (h : Ker a x) :
    ∃ g, L.SameJet r g 1 ∧ pt (r+1) L g = a := by
  subst x
  have hs : (src ..).app a = L.pt := by
    rw [← src_lower_app a le_self_add, h, src_refl_app]
  obtain ⟨g,rfl⟩ := exists_pt_of_src (by positivity) _ hs
  rw [Ker, step, lower_pt, refl_pt] at h
  exact ⟨_, same_of_pt_eq h, rfl⟩

variable (i : E)

private lemma tangent_aux (h : Ker a x) :
    ∃ f : Lat.resDigit (x i) →ₗ[A] Lat.resDigit (x i),
      ∀ {L : Lats p n E A} (hx : L.pt = x) {g} (s : L.SameJet r g 1),
        pt (r+1) L g = a → f = Lat.tan (congrFun hx i) (s i) := by
  obtain ⟨L,hx⟩ := Lats.pt_bijective.surjective x
  obtain ⟨g,s,rfl⟩ := ker_exists_pt hx h
  refine ⟨Lat.tan (congrFun hx i) (s i), ?_⟩
  intro L' hx' g' s' he
  obtain rfl := Lats.pt_bijective.injective (hx.trans hx'.symm)
  exact (Lat.tan_eq_iff ..).mpr (same_of_pt_eq he.symm i)

def tangent (h : Ker a x) : (Q p k n i).obj x →ₗ[A] (Q p k n i).obj x :=
  (tangent_aux i h).choose

lemma tangent_eq (h : Ker a x) (hx : L.pt = x) (s : L.SameJet r g 1)
    (he : pt (r+1) L g = a) :
    tangent i h = Lat.tan (congrFun hx i) (s i) :=
  (tangent_aux i h).choose_spec hx s he


lemma eq_of_tangent (h : Ker a x) (h' : Ker b x)
    (hf : ∀ i, tangent i h = tangent i h') : a = b := by
  obtain ⟨L,hx⟩ := Lats.pt_bijective.surjective x
  obtain ⟨g,s,rfl⟩ := ker_exists_pt hx h
  obtain ⟨g',s',rfl⟩ := ker_exists_pt hx h'
  refine pt_same (fun i => ?_)
  specialize hf i
  rw [tangent_eq i h hx s rfl,tangent_eq i h' hx s' rfl] at hf
  exact (Lat.tan_eq_iff ..).mp hf

lemma exists_tangent (hr : 0 < r)
    (f : ∀ i, (Q p k n i).obj x →ₗ[A] (Q p k n i).obj x) :
    ∃ a, ∃ h : Ker (r := r) a x, ∀ i, tangent i h = f i := by
  obtain ⟨L,hx⟩ := Lats.pt_bijective.surjective x
  choose g s hs using fun i => Lat.exists_tan (congrFun hx i) hr (f i)
  have hg : L.SameJet r g 1 := s
  exact ⟨_, ker_pt hx hg, fun i => (tangent_eq i _ hx hg rfl).trans (hs i)⟩

lemma tangent_follow (hr : 0 < r) (h : Ker a x) (h' : Ker b x) (e)
    (hc : Ker (follow a b e) x) :
    tangent i hc = tangent i h + tangent i h' := by
  obtain ⟨L,hx⟩ := Lats.pt_bijective.surjective x
  obtain ⟨g,s,rfl⟩ := ker_exists_pt hx h
  obtain ⟨g',s',rfl⟩ := ker_exists_pt hx h'
  have m : L.SameJet r (g'*g) 1 := by
    simpa using s.mul (k := g') (k' := 1) (by rw [s.tgt,Lats.gauge_one]; exact s')
  rw [tangent_eq i hc hx m (follow_pt_eq ..).symm,
    tangent_eq i h hx s rfl, tangent_eq i h' hx s' rfl]
  exact Lat.tan_mul _ hr ..

lemma tangent_map {x' : latSpace p k n E B} {a'} (φ : A ⟶ B)
    (h : Ker a x) (h' : Ker a' x')
    (ex : (latSpace p k n E).map φ x = x') (ea : (isoJet p k n E (r+1)).map φ a = a') (v) :
    (Q p k n i).map φ ex (tangent i h v) = tangent i h' ((Q p k n i).map φ ex v) := by
  subst x'; subst a'
  obtain ⟨L,rfl⟩ := Lats.pt_bijective.surjective x
  obtain ⟨g,s,rfl⟩ := ker_exists_pt rfl h
  have m := s.map φ.hom.toRingHom
  rw [map_one] at m
  rw [tangent_eq i h rfl s rfl,
    tangent_eq i h' (L.pt_map φ) m (map_pt ..).symm]
  exact (Lat.tan_map ..).symm

end Higher
end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
