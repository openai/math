module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calibration
public import OAI.NumberTheory.Langlands.AG.Acyclic
public import OAI.NumberTheory.Langlands.AG.BivHomotopy
import OAI.NumberTheory.Langlands.AG.Op.CalibrateTest
import OAI.NumberTheory.Langlands.AG.Op.CalibrateCompose
import OAI.NumberTheory.Langlands.AG.CalibrationHomotopy
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetInvariant

/-!
# Calibration for jet orientations

The calibration transform adding a universal lattice is invertible
on operation spaces.

* When the lattice on Y can be classified via a strongly oriented S,
  use an auxiliary base X × S. Over this base the source of calibrated
  cycles (the space adding the universal lattice and an isomorphism)
  is a base change from X × S, and acyclic over it. So invertibility
  follows from acyclicity and strong orientations.
* Use calibrate calculus to reduce to tests up to homotopy.
* Classification up to an isomorphism suffices, by invariance.
-/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [BM (Space k)] [Biv (Space k)] {l : ℕ∞}

variable (p k n E l) in
@[expose] public def Classifiable : Prop :=
  ∀ {Y : Space k} [Good Y] (i : Y ⟶ latSpace p k n E),
    ∃ (Z S : Space k) (f : Z ⟶ Y) (u : Z ⟶ S) (t : S ⟶ latSpace p k n E)
      (a : Z ⟶ isoJet p k n E l) (α : Op (toPt S)) (d : ℤ),
      BHomotopy f ∧ α.Strong d ∧ a ≫ src .. = f ≫ i ∧ a ≫ tgt .. = u ≫ t


variable {X X' Y P W : Space k} {f : Y ⟶ X}
  {a : X' ⟶ X} {t : X' ⟶ latSpace p k n E}
  (d : IsPullback a t (toPt _) (toPt _))
  {b : P ⟶ Y} {q : P ⟶ X'} (s : IsPullback b q f a) {i : Y ⟶ latSpace p k n E}
  {j : W ⟶ P} {c : W ⟶ isoJet p k n E l}
  (r : IsPullback c j (ends ..) (prod.lift (q ≫ t) (b ≫ i)))

include d s r in
omit [BM (Space k)] [Biv (Space k)] in
public lemma target_square : IsPullback c (j ≫ b) (tgt ..) i := by
  have ds : IsPullback b (q ≫ t) (toPt _) (toPt _) := s.paste_vert d
  have prodSq : IsPullback (prod.lift (q ≫ t) (b ≫ i)) b prod.snd i :=
    .of_right ds.flip rfl (prod.isPullback ..)
  exact r.paste_vert prodSq

variable {θ : Op (ends p k n E l)} {m : ℤ}


def Cal (θ : Op (ends p k n E l)) (m : ℤ) (f : Y ⟶ X)
    (i : Y ⟶ latSpace p k n E) : Prop :=
  ∀ {X' P W : Space k} {a : X' ⟶ X} {t : X' ⟶ latSpace p k n E}
    (_ : IsPullback a t (toPt _) (toPt _))
    {b : P ⟶ Y} {q : P ⟶ X'} (s : IsPullback b q f a)
    {j : W ⟶ P} {c : W ⟶ isoJet p k n E l}
    (r : IsPullback c j (ends ..) (prod.lift (q ≫ t) (b ≫ i)))
    {f' : W ⟶ X'} (e : j ≫ q = f'),
    Op.GradedIso (Op.calibrate s (θ.base r) e) m

namespace Cal

variable (ht : θ.Strong m) (ac : BAcyclic (src p k n E l))
include ht ac


lemma via (hf : BRep f) {Z : Space k} (g : Y ⟶ Z) {v : Z ⟶ X}
    {α : Op v} {m' : ℤ}
    (ha : α.Strong m') (eg : g ≫ v = f) (w : Z ⟶ latSpace p k n E) :
    Cal θ m f (g ≫ w) := by
  intro X' P W a t d b q s j c r f' e
  obtain ⟨P₀,b₀,q₀,s₀⟩ := obtain_pb v a
  obtain ⟨W₀,c₀,j₀,r₀⟩ := obtain_pb (ends p k n E l) (prod.lift (q₀ ≫ t) (b₀ ≫ w))

  obtain ⟨g₁,S,eq⟩ := map_pb s.flip s₀.flip eg
  have ew : g₁ ≫ prod.lift (q₀ ≫ t) (b₀ ≫ w) = prod.lift (q ≫ t) (b ≫ g ≫ w) := by
    apply prod.hom_ext <;> simp
    · rw [← Category.assoc, eq]
    · rw [← Category.assoc, S.w, Category.assoc]
  obtain ⟨g₂,U,ec⟩ := map_pb r r₀ ew
  have em : g₂ ≫ j₀ ≫ q₀ = f' := by
    rw [← Category.assoc,U.w,Category.assoc,eq,e]
  have et : (θ.base r₀).base U = θ.base r := by
    rw [Op.base_base]
    exact θ.base_congr ec ew
  have hg := ha.rep.of_comp (eg.symm ▸ hf)
  have h' := (acyclic_tgt ac).base (target_square d s₀ r₀)
  rw [← et]
  refine Op.gradedIso_calibrate_of_strong s₀ _ rfl S.flip U eg eq em s e
    (ht.base r₀) ha hg ⟨h'.bijective hg _, ?_⟩
  intro β i
  rw [add_zero]
  exact h'.degree_iff hg _ _ _


lemma via_space (hf : BRep f) {S : Space k} (u : Y ⟶ S)
    {α : Op (toPt S)} {d : ℤ} (ha : α.Strong d) (v : S ⟶ latSpace p k n E) :
    Cal θ m f (u ≫ v) :=
  via ht ac hf (prod.lift f u) (ha.base (prod.isPullback ..).flip) rfl (prod.snd ≫ v)


lemma of_arrow [Finite E] {o : Y ⟶ latSpace p k n E} (g : Y ⟶ isoJet p k n E l)
    (es : g ≫ src .. = i) (et : g ≫ tgt .. = o) (h : Cal θ m f o) : Cal θ m f i := by
  intro X' P W a t d b q s j c r f' e
  have e' : (b ≫ g) ≫ src .. = b ≫ i := by rw [Category.assoc, es]
  rw [← base_right r (b ≫ g) e' ac (ht.base r).rep]
  simp only [Category.assoc, et]
  exact h d s _ e

variable [GradeLaw (Space k)]

omit ac in
lemma of_cover (hf : BRep f) {Z : Space k} {g : Z ⟶ Y}
    (hg : BHomotopy g) (h : Cal θ m (g ≫ f) (g ≫ i)) : Cal θ m f i := by
  intro X' P W a t d b q s j c r f' e
  obtain ⟨Q,b',g₁,S⟩ := obtain_pb g b
  obtain ⟨V,g₂,j',U⟩ := obtain_pb j g₁
  have ew : j' ≫ g₁ ≫ q = g₂ ≫ f' := by
    rw [← Category.assoc, ← U.w, Category.assoc, e]
  have hr : BRep f' := e ▸ (ht.rep.base r).comp (hf.base s)
  obtain ⟨β,d',hb⟩ := hg
  refine Op.gradedIso_calibrate_of_cover s _ e S U rfl rfl rfl (S.paste_vert s)
    ew ?_ hf (ht.rep.base r) hb.rep β (hb.gradedIso_right hf _) ((hb.base _).gradedIso_right hr _)

  have eq : g₁ ≫ prod.lift (q ≫ t) (b ≫ i) = prod.lift ((g₁ ≫ q) ≫ t) (b' ≫ g ≫ i) :=
    prod.hom_ext rfl (by simp; rw [← Category.assoc, ← S.w, Category.assoc])
  simp only [Op.base_base,eq]
  exact h d (S.paste_vert s) _ ew


variable [Finite E] (h : Classifiable p k n E l)
include h

lemma on_good [Good Y] (hf : BRep f) : Cal θ m f i := by
  obtain ⟨Z,S,g,u,t,a,α,d,hg,ha,es,et⟩ := h i
  exact of_cover ht hf hg <|
    of_arrow ht ac a es et <|
    via_space ht ac (hg.rep.comp hf) u ha t

lemma all (hf : BRep f) : Cal θ m f i := by
  intro X' P W a t d b q s j c r f' e
  have hr := ht.base r
  apply Op.calibrate.gradedIso_of_test _ _ _ hr.degree hf hr.rep
  intro T U _ u v g t₀ T' Q U' x u' w z q' s₀ v' k' r₀ b' s' eq
  have D : IsPullback x (u' ≫ t) (toPt _) (toPt _) := w.paste_vert d
  have E : z ≫ prod.lift (q ≫ t) (b ≫ i) = prod.lift (q' ≫ u' ≫ t) (b' ≫ v ≫ i) := by
    apply prod.hom_ext <;> simp
    · rw [← Category.assoc,s₀.w,Category.assoc]
    · rw [← Category.assoc, ← eq, Category.assoc]
  simp only [Op.base_base, E]
  have := hf t₀
  exact on_good ht ac h (hf.base t₀) D s' _ _

end Cal


public theorem calibration [Finite E] [GradeLaw (Space k)]
    [JetOrientation p k n E] [JetOrientationLaws p k n E]
    (h : ∀ (l : ℕ), 0 < l → Classifiable p k n E l)
    (ac : ∀ (l : ℕ), 0 < l → BAcyclic (src p k n E l)) :
    JetCalibration p k n E where
  iso := by
    intro l hl X X' Y P W f hf a t d b q s i j c r f' e
    exact Cal.all (JetOrientationLaws.strong _) (ac _ hl) (h _ hl) hf d s r e

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
