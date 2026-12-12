module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Sections
import Mathlib.AlgebraicGeometry.SpreadingOut

/-!
# Torsors under algebraic groups

As for `Extension`, using local-ring valued points to require sections,
equivalent (in our setting) to having local sections.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}}

/-- Zariski locally trivial torsor. -/
structure Torsor (G : AGp S) (X : SFT S) where
  E : SFT S
  p : E ⟶ X
  act {R : Type} [CommRing R] {s : S.pt R} : E.pt s → G.pt s → E.pt s
  map_act {R R' : Type} [CommRing R] [CommRing R'] {s : S.pt R}
    (y : E.pt s) (g : G.pt s) (φ : R →+* R') :
    (act y g).map φ = act (y.map φ) (G.map φ rfl g)
  act_zero {R : Type} [CommRing R] {s : S.pt R} (y : E.pt s) :
    act y 0 = y
  act_act {R : Type} [CommRing R] {s : S.pt R} (y : E.pt s) (g g' : G.pt s) :
    act (act y g) g' = act y (g+g')
  p_act {R : Type} [CommRing R] {s : S.pt R} (y : E.pt s) (g : G.pt s) :
    p.pt (act y g) = p.pt y
  inj {R : Type} [CommRing R] {s : S.pt R} (y : E.pt s) :
    Function.Injective (act y)
  transitive {R : Type} [CommRing R] {s : S.pt R} {y y' : E.pt s}
    (e : p.pt y = p.pt y') :
    ∃ g : G.pt s, act y g = y'
  surj {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} (x : X.pt s) :
    ∃ y, p.pt y = x

variable {G H K : AGp S} {X Y : SFT S}

section

variable {R R' : Type} [CommRing R] [CommRing R'] {s : S.pt R} {s' : S.pt R'}
  (φ : R →+* R') (h : s.map φ = s')

lemma transferPt_rfl (x : X.pt s) : transferPt X φ rfl x = x.map φ := rfl

@[simp] lemma transferPt_val (x : X.pt s) : (transferPt X φ h x).val = x.val.map φ := rfl

@[simp] lemma pt_transferPt (f : X ⟶ Y) (x : X.pt s) :
    f.pt (transferPt X φ h x) = transferPt Y φ h (f.pt x) :=
  Subtype.ext (Scheme.pt.pt_map ..)

@[simp] lemma transferPt_id (x : X.pt s) :
    transferPt X (.id _) s.map_id x = x :=
  Subtype.ext x.val.map_id

@[simp] lemma transferPt_comp {R'' : Type} [CommRing R''] {s'' : S.pt R''}
    (ψ : R' →+* R'') (h' : s'.map ψ = s'') (x : X.pt s) :
    transferPt X ψ h' (transferPt X φ h x) =
      transferPt X (ψ.comp φ) (by rw [← s.map_map, h, h']) x :=
  Subtype.ext (x.val.map_map ..)

lemma transferPt_eq {ψ : R →+* R'} {h' : s.map ψ = s'} (e : φ = ψ) :
    transferPt X φ h = transferPt X ψ h' := by subst ψ; rfl

lemma transferPt_rawEquiv (x : G.pt s) :
    transferPt G.alg φ h (G.rawEquiv _ x) = G.rawEquiv _ (G.map φ h x) := rfl

end

namespace Torsor

attribute [simp] act_zero act_act p_act

variable (T : G.Torsor X)
variable {R R' : Type} [CommRing R] [CommRing R'] {s : S.pt R}

/-- Difference (from `y` to `y'`). -/
def diff (y y' : T.E.pt s) (e : T.p.pt y = T.p.pt y') : G.pt s :=
  (T.transitive e).choose

variable {y y' y'' : T.E.pt s}

@[simp] lemma act_diff (e : T.p.pt y = T.p.pt y') :
    T.act y (T.diff y y' e) = y' :=
  (T.transitive e).choose_spec

lemma diff_eq_iff (e : T.p.pt y = T.p.pt y') (g : G.pt s) :
    T.diff y y' e = g ↔ T.act y g = y' :=
  ⟨fun h => h ▸ T.act_diff e, fun h => T.inj y ((T.act_diff e).trans h.symm)⟩

@[simp] lemma diff_self (y : T.E.pt s) : T.diff y y rfl = 0 := by
  rw [diff_eq_iff, act_zero]

@[simp] lemma diff_eq_zero (e : T.p.pt y = T.p.pt y') :
    T.diff y y' e = 0 ↔ y = y' := by rw [diff_eq_iff, act_zero]

@[simp] lemma diff_add_diff (e : T.p.pt y = T.p.pt y') (e' : T.p.pt y' = T.p.pt y'') :
    T.diff y y' e + T.diff y' y'' e' = T.diff y y'' (e.trans e') := by
  symm; rw [diff_eq_iff, ← act_act, act_diff, act_diff]

lemma neg_diff (e : T.p.pt y = T.p.pt y') :
    - T.diff y y' e = T.diff y' y e.symm := by
  rw [neg_eq_iff_add_eq_zero, diff_add_diff, diff_self]

@[simp] lemma diff_act (g : G.pt s) (e : T.p.pt y = T.p.pt (T.act y' g)) :
    T.diff y (T.act y' g) e = T.diff y y' (by simpa using e) + g := by
  rw [diff_eq_iff, ← act_act, act_diff]

@[simp] lemma diff_act_left (g : G.pt s) (e : T.p.pt (T.act y g) = T.p.pt y') :
    T.diff (T.act y g) y' e = T.diff y y' (by simpa using e) - g := by
  rw [diff_eq_iff, act_act, add_sub_cancel, act_diff]

variable {s' : S.pt R'}

lemma transfer_act (φ : R →+* R') (h : s.map φ = s') (y : T.E.pt s) (g : G.pt s) :
    transferPt T.E φ h (T.act y g) = T.act (transferPt T.E φ h y) (G.map φ h g) := by
  subst s'; exact T.map_act ..

lemma map_diff (φ : R →+* R') (h : s.map φ = s') (e : T.p.pt y = T.p.pt y') :
    G.map φ h (T.diff y y' e) =
      T.diff (transferPt _ φ h y) (transferPt _ φ h y') (by simp [e]) := by
  symm; rw [diff_eq_iff, ← transfer_act, act_diff]

def chart (σ : Y ⟶ T.E) : Y.prod G.alg ⟶ T.E :=
  SFT.Hom.ofPt
    (fun t => T.act (σ.pt ((SFT.fst _ _).pt t)) (G.run (SFT.snd _ _) t))
    (by intros; simp [map_act])

lemma chart_pt (σ : Y ⟶ T.E) (t : (Y.prod G.alg).pt s) :
    (T.chart σ).pt t = T.act (σ.pt ((SFT.fst _ _).pt t)) (G.run (SFT.snd _ _) t) := by
  rw [chart, SFT.Hom.ofPt_pt]
  intros; simp [map_act]

@[simp] lemma chart_pair (σ : Y ⟶ T.E) (x : Y.pt s) (a : G.alg.pt s) :
    (T.chart σ).pt (SFT.pairPt x a) = T.act (σ.pt x) ((G.rawEquiv _).symm a) := by
  simp [chart_pt, run]

lemma chart_pb {j : Y ⟶ X} {σ : Y ⟶ T.E} (w : σ ≫ T.p = j) :
    IsPullback (T.chart σ) (SFT.fst _ _) T.p j := by
  subst j
  refine .of_sftPt (SFT.Hom.ext_pt _ _ (by intros; simp [chart_pt])) ?_ ?_
  · intro R _ s a b e e'
    rw [chart_pt, chart_pt, e'] at e
    have f := (G.rawEquiv s).symm.injective (T.inj _ e)
    rw [← SFT.pairPt_fst_snd a, e', f, SFT.pairPt_fst_snd]
  · intro R _ s y x e
    rw [SFT.pt_comp] at e
    exact ⟨SFT.pairPt x (G.rawEquiv _ (T.diff (σ.pt x) y e.symm)), by simp, by simp⟩

variable [IsLocallyNoetherian S]

lemma exists_section (x : X.X) :
    ∃ U : X.X.Opens, x ∈ U ∧
      ∃ σ : X.openSub U ⟶ T.E, σ ≫ T.p = X.openImm U := by
  obtain ⟨y,hy⟩ := T.surj ⟨X.X.ptOs x,rfl⟩
  have w : y.val.hom ≫ T.p.hom = X.X.fromSpecStalk x ≫ 𝟙 _ := by
    rw [Category.comp_id]
    exact congrArg Scheme.pt.hom (congrArg Subtype.val hy)
  obtain ⟨U,hx,f,-,hf⟩ := spread_out_of_isGermInjective' _ _ _ w
  rw [Category.comp_id] at hf
  refine ⟨U,hx,⟨f,?_⟩,SFT.Hom.ext hf⟩
  rw [← T.p.over, ← Category.assoc, hf]

lemma local_property (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget P]
    [P.IsStableUnderBaseChange] (hG : P G.alg.π) : P T.p.hom := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
  intro x
  obtain ⟨U,hx,σ,w⟩ := T.exists_section x
  have pb := SFT.isPullback_hom (T.chart_pb w)
  rw [SFT.openImm_hom] at pb
  refine ⟨U,hx,?_⟩
  rw [← (isPullback_morphismRestrict T.p.hom U).flip.isoIsPullback_hom_snd _ _ pb,
      P.cancel_left_of_respectsIso]
  exact P.of_isPullback (SFT.prod_pb ..).flip hG

end Torsor

namespace Extension

variable {i : G ⟶ H} {p : H ⟶ K}

/-- An extension as a torsor. -/
def torsor (h : Extension i p) : G.Torsor K.alg where
  E := H.alg
  p := p.alg
  act y g := H.rawEquiv _ ((H.rawEquiv _).symm y + i.pt _ g)
  map_act _ _ _ := by simp [map_rawEquiv, symm_rawEquiv_map]
  act_zero _ := by simp
  act_act _ _ _ := by simp [add_assoc]
  p_act _ _ := by simp [h.zero_pt]
  inj y := by
    intro x x' e
    simpa [(h.inj _).eq_iff] using e
  transitive := by
    intro R _ s y y' e
    obtain ⟨y,rfl⟩ := (H.rawEquiv s).surjective y
    obtain ⟨y',rfl⟩ := (H.rawEquiv s).surjective y'
    simp at e
    obtain ⟨x,hx⟩ := (h.exact s (y' - y)).mp (by simp [e])
    exact ⟨x,by simp [hx]⟩
  surj := by
    intro R _ _ s x
    obtain ⟨y,hy⟩ := h.surj _ ((K.rawEquiv s).symm x)
    exact ⟨H.rawEquiv s y, by simp [hy]⟩

end Extension

end OAI.NumberTheory.Transcendence.AGp
