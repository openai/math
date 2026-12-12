module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Fil
public import OAI.NumberTheory.Transcendence.Deep.TrayEff.Basic
public import OAI.NumberTheory.Transcendence.Deep.TraySh.UValid
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiData

/-!
# Working with effective trays

Link to the effective complexes API, and wrappers for the universal
tray in the notation for period comparison.

`repCDGA` and `repFrameFil`: with `[ERep A]` on a CDGA (resp.
frame), represent elements of the complex (resp. filtered complex)
by their value in A.

`open scoped OAI.NumberTheory.Transcendence.Effective.EffectiveU` for eff rules for
fil. Use `eff_have` with `EffectiveU.basicUniv` and
`EffectiveU.basicUnivMap` to specialize to universal trays.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Tray

instance repCDGA (A : CDGA) [ERep A] (i : ℤ) : ERep (A.cx.E i) :=
  repPiece A i

instance repFrameFil (T : Frame) [ERep T] (i : ℕ) (n : ℤ) :
    ERep ((T.fil i).cx.E n) :=
  inferInstanceAs (ERep { x : T.cx.E n // x ∈ T.fil i n })

namespace EffectiveU

/-! ## Piece -/

@[effect] lemma pieceOps :
    Can (ALL (A : GA) [ERep A], ringOps A ⟶ₑ ALL i : ℤ, addGroupOps (A.Piece i)) := by
  eff_intro' A i
  eff_split
  · eff_split
    · eff_change getE (0 : A)
      eff
    · eff_intro x y
      eff_change getE (x.val + y.val)
      eff
  · eff_intro x
    eff_change getE (-x.val)
    eff

@[effect] lemma pieceEq :
    Can (ALL (A : GA) [ERep A], semiEqE A ⟶ₑ ALL i : ℤ, semiEqE (A.Piece i)) := by
  eff_intro' A i x y
  rw [← GA.Piece.val_injective.eq_iff]
  eff

@[effect] lemma pieceEnum :
    Can (ALL (A : GA) [ERep A], gaData A ⟶ₑ INPUT i : ℤ, enumerate (A.Piece i)) := by
  eff_intro' A i
  eff_apply can_enum_surj {x : A // x ∈ A.deg i} (A.Piece i) (fun x => ⟨x.val, x.property⟩)
    (fun x => ⟨⟨x.val, x.property⟩, rfl⟩)
  · eff
  · eff

@[effect] lemma deg0Mul :
    Can (ALL (A : GA) [ERep A], mulOps A ⟶ₑ mulOps A.deg0) := by
  eff_intro' A
  eff_split
  · eff_change getE (1 : A)
    eff
  · eff_intro x y
    eff_change getE (x.val * y.val)
    eff

example :
    Can (ALL (A : GA) [ERep A], gaData A ⟶ₑ enumRing A.deg0) := by eff

/-! ## Cx -/

@[effect] lemma cxData :
    Can (ALL (A : CDGA) [ERep A], cdgaData A ⟶ₑ cxOps A.cx) := by
  eff_intro' A
  eff_split
  · eff_intro i
    eff_change addGroupOps (A.Piece i)
    eff_apply pieceOps A.toGA i
    eff
  · eff_intro' i j h x
    eff_change getE (A.d x.val)
    eff

@[effect] lemma cxMap :
    Can (ALL (A B : CDGA) [ERep A] [ERep B] (φ : A.Hom B),
      getE ⇑φ.f ⟶ₑ getE φ.cx) := by
  eff_intro' A B φ i x
  eff_change getE (φ.f x.val)
  eff

example :
    Can (ALL (A : CDGA) [ERep A], cdgaData A ⟶ₑ
      INPUT i, semiEqE (A.cx.E i) ∧ₑ enumerate (A.cx.E i)) := by
  eff_intro' A (i, hi)
  eff_split
  · eff_change semiEqE (A.Piece i)
    eff_apply pieceEq A.toGA i
    eff
  · eff_change enumerate (A.Piece i)
    eff_apply pieceEnum A.toGA i
    · eff
    · eff_apply hi

/-! ## Fil -/

@[scoped effect] lemma filVal :
    Can (ALL (A : Frame) [ERep A] (i : ℕ) (n : ℤ),
      INPUT x : (A.fil i).cx.E n, getE (A.filVal x)) := by
  eff_intro' A i n (x,h)
  eff_apply h

@[effect] lemma filMk :
    Can (ALL (A : Frame) [ERep A] (i : ℕ) (n : ℤ),
      INPUT (x : A), ALL hd hf, getE (A.filMk (n := n) (i := i) x hd hf)) := by
  eff_intro' A i n (x,h) _ _
  eff_apply h

@[scoped effect] lemma filData :
    Can (ALL (A : Frame) [ERep A] (i : ℕ), trayFrameData A ⟶ₑ cxOps (A.fil i).cx) := by
  eff_intro' A i
  eff_split
  · eff_intro n
    eff_split
    · eff_split
      · eff_change getE (0 : A)
        eff
      · eff_intro x y
        eff_change getE (A.filVal x + A.filVal y)
        eff
    · eff_intro x
      eff_change getE (-A.filVal x)
      eff
  · eff_intro' n m e x
    eff_change getE (A.d (A.filVal x))
    eff

@[scoped effect] lemma filMap :
    Can (ALL (A B : Frame) [ERep A] [ERep B] (i : ℕ) (φ : A.Hom B),
      getE ⇑φ.f ⟶ₑ getE (φ.fil i)) := by
  eff_intro' A B i φ n x
  eff_change getE (φ.f (A.filVal x))
  eff

@[scoped effect] lemma filEq :
    Can (ALL (A : Frame) [ERep A] (i : ℕ) (n : ℤ),
      semiEqE A ⟶ₑ semiEqE ((A.fil i).cx.E n)) := by
  eff_intro' A i n x y
  rw [← A.filVal_injective.eq_iff]
  eff

@[scoped effect] lemma filEnum :
    Can (ALL (A : Frame) [ERep A], trayFrameData A ⟶ₑ
      INPUT (i : ℕ) (n : ℤ), enumerate ((A.fil i).cx.E n)) := by
  eff_intro' A i n
  eff_change enumerate {x : A.Piece n // x.val ∈ A.F i}
  eff

@[scoped effect] lemma filι :
    Can (ALL (A : Frame) [ERep A] (i : ℕ), getE (A.fil i).ι) := by
  eff_intro' A i n (x,h)
  eff_apply h

@[scoped effect] lemma filInclusion :
    Can (ALL (A : Frame) [ERep A] (i j : ℕ) (h : A.fil i ≤ A.fil j),
      getE (Cx.Subcomplex.inclusion h)) := by
  eff_intro' A i j h n (x,k)
  eff_apply k

/-! ## PDBase notation -/

example (R : Type) [CommRing R] [ERep R] (P : PLRing.{0,0}) [ERep P.A] [ERep P.M]
    (c : (Prelog.units R).bundle.Hom P) (hc : (PDBase.basic R).Valid c) (L : ℕ∞) :
    ERep (hc.univ L) := inferInstance

theorem inputs :
    Can (ALL (R : Type) [CommRing R] [ERep R]
        (P : PLRing.{0,0}) [ERep P.A] [ERep P.M]
        (c : (Prelog.units R).bundle.Hom P) (hc : (PDBase.basic R).Valid c),
      enumRing R ⟶ₑ plData P ⟶ₑ getE ⇑c.ring ⟶ₑ
      INPUT L, uData (R := R) L hc.boundary) := by
  eff_intro' R P c hc L
  eff_split
  · eff
  eff_split
  · eff
  eff_split
  · eff
  eff_intro x
  eff_via c.ring x
  · eff
  · exact (PLRing.Hom.congr_ring hc.boundary_drop x).symm

/-- Effective global U object over a basic base. -/
theorem basicUniv [EffectiveU] :
    Can (ALL (R : Type) [CommRing R] [ERep R]
        (P : PLRing.{0,0}) [ERep P.A] [ERep P.M]
        (c : (Prelog.units R).bundle.Hom P) (hc : (PDBase.basic R).Valid c),
      enumRing R ⟶ₑ plData P ⟶ₑ getE ⇑c.ring ⟶ₑ
      INPUT L, trayFrameData (hc.univ L)) := by
  eff_intro' R P c hc L
  eff_apply univ R P L hc.boundary eff_fst
  eff_apply inputs R P c hc L <;> eff

/-- Effective global U map, at a square. -/
theorem basicUnivMap :
    Can (ALL (R : Type) [CommRing R] [ERep R]
        (P : PLRing.{0,0}) [ERep P.A] [ERep P.M]
        (c : (Prelog.units R).bundle.Hom P) (hc : (PDBase.basic R).Valid c)
        (S : Type) [CommRing S] [ERep S]
        (Q : PLRing.{0,0}) [ERep Q.A] [ERep Q.M]
        (g : (Prelog.units S).bundle.Hom Q) (hg : (PDBase.basic S).Valid g)
        (L K : ℕ∞) (le : K ≤ L) (φ : _) (m : (PDBase.basic R).Map (PDBase.basic S) φ)
        (p : P.Hom Q) (h : p.comp c = g.comp φ),
      getE ⇑φ.ring ⟶ₑ getE ⇑p.ring ⟶ₑ getE ⇑p.map ⟶ₑ
      getE ⇑(hc.map hg le m p h).f) := by
  eff_intro' R P c hc S Q g hg L K le φ m p h
  eff_apply map R P L hc.boundary S Q K hg.boundary le
    ((PDBase.basic R).trayMap (PDBase.basic S) φ m) p (hc.square hg m h)
  · eff_change getE ⇑φ.ring
    eff
  · eff
  · eff

end EffectiveU

/-! ## Tests -/

open scoped EffectiveU

example [EffectiveU] :
    Can (ALL (R : Type) [CommRing R] [ERep R]
        (P : PLRing.{0,0}) [ERep P.A] [ERep P.M]
        (c : (Prelog.units R).bundle.Hom P) (hc : (PDBase.basic R).Valid c),
      enumRing R ⟶ₑ plData P ⟶ₑ getE ⇑c.ring ⟶ₑ
      INPUT (L : ℕ∞) (i : ℕ), cxOps ((hc.univ L).fil i).cx ∧ₑ
        (INPUT (n : ℤ), semiEqE (((hc.univ L).fil i).cx.E n) ∧ₑ
          enumerate (((hc.univ L).fil i).cx.E n))) := by
  eff_intro' R P c hc L i
  eff_have := EffectiveU.basicUniv R P c hc L
  all_goals eff

example [EffectiveU] :
    Can (ALL (R : Type) [CommRing R] [ERep R]
        (P : PLRing.{0,0}) [ERep P.A] [ERep P.M]
        (c : (Prelog.units R).bundle.Hom P) (hc : (PDBase.basic R).Valid c),
      enumRing R ⟶ₑ plData P ⟶ₑ getE ⇑c.ring ⟶ₑ
      INPUT (L : ℕ∞) (n : ℤ), enumerate ((hc.univ L).cx.E n)) := by
  eff_intro' R P c hc (L, hL) (n, hn)
  eff_have := EffectiveU.basicUniv R P c hc L
  · eff
  · eff
  · eff
  · eff_apply hL
  · eff_change enumerate ((hc.univ L).toFrame.toCDGA.Piece n)
    eff_apply EffectiveU.pieceEnum (hc.univ L).toFrame.toCDGA.toGA n
    · eff
    · eff_apply hn

end OAI.NumberTheory.Transcendence.Effective
