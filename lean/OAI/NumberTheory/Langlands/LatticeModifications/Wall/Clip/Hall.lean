module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Net.Etale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Through
public import OAI.NumberTheory.Langlands.AG.Dense
import OAI.NumberTheory.Langlands.AG.RedCore
import OAI.NumberTheory.Langlands.AG.PerfectionLocalization
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
Perfect test points with regular parameter.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

open AG Space _root_.CategoryTheory

variable {R : Roster} {X Y : Space R.k} {G : GD X} {H : GD Y}
  {t : Parameter G} {s : Parameter H}
  {A B : R.Alg} {x : X A}

/-- Sound test point: perfect ring with regular parameter. -/
structure Sound (t : Parameter G) (x : X A) : Prop where
  perfect : PerfectRing A R.p
  reg : IsLeftRegular (t.val x)

lemma Sound.push {f : X ⟶ Y} (h : Along t s f) (p : Sound t x) :
    Sound s (f.app x) :=
  ⟨p.perfect, by rw [h]; exact p.reg⟩

lemma Sound.flat (p : Sound t x) (φ : A ⟶ B) (f : φ.hom.toRingHom.Flat)
    (b : PerfectRing B R.p) : Sound t (X.map φ x) := by
  let : Algebra A B := φ.hom.toRingHom.toAlgebra
  have : Module.Flat A B := f
  have r : IsRegular (t.val x) :=
    ⟨p.reg, fun _ _ e => p.reg ((mul_comm ..).trans (e.trans (mul_comm ..)))⟩
  refine ⟨b, ?_⟩
  rw [← t.map]
  exact Module.Flat.isSMulRegular_of_isRegular (M := B) r

/-- Geometry sufficient for sound test descent. -/
structure Hall (t : Parameter G) : Prop where
  charted : Charted X
  dense : Dense t.sec.zeroSetᶜ

lemma Hall.sound (h : Hall t) (x : X A) (e : Etale (ofPoint x))
    (p : PerfectRing A R.p) : Sound t x := by
  have := isReduced_of_pfrob_bij R.p A
  have op : IsOpenMap (point x) := by
    have f := e.smooth.flat.isOpenMap e.smooth.locallyFinitePresentation
    have eq : point x = ptMap (ofPoint x) ∘ (ptSpec A).symm := by
      ext
      simp only [Function.comp_apply,ptMap_ofPoint, Homeomorph.apply_symm_apply]
    rw [eq]
    exact f.comp (ptSpec A).symm.isOpenMap
  refine ⟨p,fun a b eq => ?_⟩
  by_contra ne
  have hg : (PrimeSpectrum.basicOpen (a-b) : Set (PrimeSpectrum A)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro e
    exact ne (sub_eq_zero.mp (((PrimeSpectrum.basicOpen_eq_bot_iff _).mp
      (SetLike.coe_injective e)).eq_zero))
  obtain ⟨q,hq,w⟩ := (h.dense.preimage op).inter_open_nonempty _
    PrimeSpectrum.isOpen_basicOpen hg
  rw [Set.mem_preimage, Set.mem_compl_iff, ← point_toResidue, t.sec.zeroSet_field] at w
  have wn : toResidue q (t.val x) ≠ 0 := by rw [t.map]; exact w
  apply (PrimeSpectrum.mem_basicOpen _ _).mp hq
  rw [← primeMap_toResidue q ⊥]
  change (toResidue q).hom (a-b) = 0
  rw [map_sub, sub_eq_zero]
  apply mul_left_cancel₀ wn
  change (toResidue q).hom _ * _ = (toResidue q).hom _ * _
  rw [← map_mul, ← map_mul]
  exact congrArg _ eq

def sounds (t : Parameter G) : Net X where
  good := Sound t

variable {ι : Type}

def frames (t : Parameter G) (L : ι → QC.Line X) : Net X where
  good x := Sound t x ∧ ∀ i, Nonempty ((L i).Frame x)

/-- Broader net for specialization; includes all perfect points of
the special support. -/
def fronts (u : EStamp G) : Net X where
  good {A} x := PerfectRing A R.p ∧ ∃ r, u.ideal.val x = Ideal.span {r}

variable [ChartedAPI R.k]

lemma Hall.frames_thick [Finite ι] (h : Hall t) (L : ι → QC.Line X) :
    (frames t L).Thick := by
  refine Net.thick_framed R.p ?_ h.charted L (fun y e p g => ⟨h.sound y e p,g⟩)
  refine ⟨fun h => h.1.perfect, ?_⟩
  intro _ _ φ x g e p
  exact ⟨g.1.flat φ e.smooth.flat.spec p, fun i => ⟨(g.2 i).some.map φ rfl⟩⟩

lemma Hall.sounds_thick (h : Hall t) : (sounds t).Thick := by
  refine Net.thick_framed R.p ?_ h.charted Empty.elim (fun y e p _ => h.sound y e p)
  refine ⟨Sound.perfect, ?_⟩
  intro _ _ φ x g e p
  exact Sound.flat g φ e.smooth.flat.spec p

lemma fronts_thick (c : Charted X) (u : EStamp G) : (fronts u).Thick := by
  apply Net.thick_framed R.p _ c (fun _ : Unit => u.L.val)
  · intro _ _ _ p f
    exact ⟨p,_,u.stamp.val_frame (f ()).some⟩
  · refine ⟨fun h => h.1, ?_⟩
    rintro _ _ φ x ⟨_,r,hr⟩ _ p
    refine ⟨p,φ r,?_⟩
    rw [u.ideal.naturality, hr, Ideal.map_span, Set.image_singleton]

omit [ChartedAPI R.k] in
lemma Sound.loc (p : Sound t x) (S : Submonoid A) :
    Sound t (X.map (toLoc S) x) := by
  apply p.flat _ (flat_toLoc _)
  have := p.perfect
  change PerfectRing (Localization S) R.p
  infer_instance

lemma Hall.le_ideal (h : Hall t) {I J : QIdeal X}
    (test : ∀ ⦃A : R.Alg⦄ [IsLocalRing A] (x : X A), Sound t x → I.val x ≤ J.val x) :
    I ≤ J := by
  apply h.sounds_thick.covers.le_ideal
  intro A x p
  apply Ideal.le_of_localization_maximal
  intro m hm
  change Ideal.map (toLoc m.primeCompl).hom _ ≤ Ideal.map (toLoc m.primeCompl).hom _
  rw [← I.naturality, ← J.naturality]
  exact test _ (Sound.loc p _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip
