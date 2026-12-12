module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Lens
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Adjacent
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Symphony
public import OAI.NumberTheory.Transcendence.MixedTate.MT.KStage
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
public import OAI.NumberTheory.Transcendence.MumfordTate.Example.KummerDefs
public import OAI.NumberTheory.Transcendence.MixedTate.MT.API
import OAI.NumberTheory.Transcendence.MixedTate.MT.Double
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated

/-!
# Perform

The motivic score. Also: connecting Kummer and Tate frames.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.MT
open DAgm MumfordTate Groups

class Instruments : Prop extends BettiDescent, ArchTateTheory, Cell.KunB

theorem Instruments.assemblyStep [BettiDescent] [ArchTateTheory] [Cell.KunB] : Instruments where

variable {k : Type} [Field k]

/-- Cells linked for Betti homology. -/
inductive Link : Cell (SchFT k) → ℤ → Cell (SchFT k) → ℤ → Prop where
  | pull {X Y i} (f : X ⟶ Y)
      (bij : ∀s : k →+* ℂ, Function.Bijective (Cell.pullB (Sp.pt s) ℚ i f)) : Link X i Y i
  | shift (X) (d : ℤ) {i j : ℤ} (h : d+i=j) : Link X i (X.shift d) j
  | symm {X Y i j} : Link X i Y j → Link Y j X i
  | trans {X Y Z i j r} : Link X i Y j → Link Y j Z r → Link X i Z r

variable {X Y : Cell (SchFT k)} {i j : ℤ}

lemma Link.iso (e : X ≅ Y) (i : ℤ) : Link X i Y i :=
  .pull e.hom (fun s => (Cell.pullBIso (Sp.pt s) ℚ i e).bijective)

lemma Link.minus (A : Cell (SmFT k)) :
    Link ((Q k).obj (A.shift (-1))).stripped 0 ((Q k).obj A).stripped 1 :=
  (Link.iso (A.mapShiftIso (SmFT.forget k) _) _).trans (.symm (.shift _ _ (by decide)))

lemma link_tate :
    Link (Qpos k 1).stripped 0 (Cell.single (Gm k)) 1 :=
  (Link.iso ((Cell.mapFunctor (SmFT.forget k)).mapIso (tateOneIso k)) _).trans
    ((Link.minus (L k)).trans
      ((Link.iso (Cell.mapPairIso (SmFT.forget k) (SmFT.torusPt 1)) _).trans
        (Link.pull _ (fun s => Cell.bijective_pullB_inCone_point (Sp.pt s) ℚ
          (Gm.sectionOf 1) one_ne_zero)).symm))

lemma link_kummer (u : kˣ) :
    Link (kummerObject u).stripped 0 (Example.cell (fun _ : Unit => u)) 1 :=
  (Link.minus (Cell.cone (DAgm.kummer u))).trans
    ((Link.iso (Cell.mapDoublePairIso (SmFT.forget k) (SmFT.torusPt 1) (SmFT.torusPt u)) _).trans
      (.pull _ (fun s => Cell.doublePairToMarks_bijective (Sp.pt s) ℚ
        (Example.sections (fun _ : Unit => u)) 1)))

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

lemma Link.arch [ArchTheory] (h : Link X i Y j) (x : Pack X i) (y : Pack Y j) :
    Nonempty (x.obj ≅ y.obj) := by
  induction h with
  | pull f bij =>
    have := x.pull_iso y f bij
    exact ⟨asIso (x.pull y f)⟩
  | shift _ _ h => exact ⟨x.shift y h⟩
  | symm _ ih => exact ⟨(ih y x).some.symm⟩
  | trans _ _ ih kh => exact ⟨(ih x (.any ..)).some ≪≫ (kh _ y).some⟩

namespace Arch

variable (s : k →+* ℂ)

lemma kummer_iso [ArchTheory] (h : Example.KummerFrames) (u : kˣ) (z : ℂ)
    (e : Complex.exp z = s u) :
    ((H 0 (kummerObject u)).sys s).Isomorphic (MixedTate.kummer z) := by
  obtain ⟨r, g⟩ := h s u z e
  rw [← g]
  exact (Folio.iso ((link_kummer u).arch (pack ..) (.any ..)).some s).trans
    (Pack.single_iso _ (Iso.refl _) r)

lemma one [ArchTateTheory] :
    Nonempty ((Glyph.tate k 1).obj ≅ H 0 (Qpos k 1)) := by
  let x : Pack (Cell.single (Gm k)) 1 := ⟨.of Unit, fun s => Gm.frames s, fun _ _ => by ext; rw [Gm.frames_d, Gm.frames_d]⟩
  refine ⟨Folio.congr ?_ ≪≫ (link_tate.arch (pack ..) x).some.symm⟩
  intro t
  change (TMatrix.tate 1).toSys = (Gm.frames t).hsys.dual
  rw [gm_dual_hsys, TMatrix.tate_toSys, RSys.linePow_one]

variable [Instruments]

lemma twist {M : DAgm k} (m : Heart (Qpos k) M) :
    Nonempty ((H 0 M).tens (Glyph.tate k 1).obj ≅ H 0 ((twistFunctor k).obj M)) := by
  have := cross_isIso (N:=Qpos k 1) (zero_add 0) (fun t => Or.inl (pure_eff t m))
  exact ⟨Folio.tensIso (Iso.refl _) one.some ≪≫
    (asIso (cross M (Qpos k 1) (zero_add 0))).symm⟩

lemma standard (a : ℕ) :
    Nonempty ((Glyph.tate k a).obj ≅ H 0 (Qpos k a)) := by
  induction a with
  | zero =>
    refine ⟨Folio.congr ?_ ≪≫ unit.symm⟩
    intro
    change (TMatrix.tate _).toSys = _
    rw [TMatrix.tate_toSys, Nat.cast_zero, RSys.linePow_zero]
  | succ a ih =>
    have g := (Folio.plus_iso (Glyph.tate k a).obj 1).some
    refine ⟨Folio.congr ?_ ≪≫ g.symm ≪≫ Folio.tensIso ih.some (Iso.refl _) ≪≫
      (twist (.line a trivial)).some ≪≫ (realize k 0).mapIso (stepping k a).some⟩
    intro t
    change (TMatrix.tate _).toSys = (TMatrix.tate a).toSys.tateTwist hTate 1
    rw [Nat.cast_succ, TMatrix.tate_toSys, TMatrix.tate_toSys, RSys.linePow_add]
    rfl

end Arch

variable (s : k →+* ℂ) [Instruments]

theorem perform_seq {M N P : DAgm k} {i : M ⟶ N} {p : N ⟶ P}
    (x : Heart (Qpos k) M) (y : Heart (Qpos k) P) (t : TPair i p) :
    Folio.Short ((Arch.realize k 0).map i) ((Arch.realize k 0).map p) := by
  obtain ⟨_, h⟩ := t
  have a := Arch.short 0 h (fun u => pure_eff u x) (fun u => pure_eff u y)
  exact a

/-- Motivic score at a chosen embedding. -/
abbrev perform : Score k where
  toScene := daStage k
  s := s
  R := Arch.realize k 0
  standard a := (Arch.standard a).some
  seq := perform_seq
  fresh _ := Arch.fresh ..
  twist := Arch.twist

lemma perform_kummer [DAK.FieldFacts] (h : Example.KummerFrames) :
    (perform s).Kummer := by
  intro M t
  obtain ⟨u, ⟨e⟩, tors⟩ := DAgm.adjacent t
  exact ⟨u, ((perform s).sys_iso e).trans
    (Arch.kummer_iso s h u _ (Complex.exp_log ((map_ne_zero s).mpr u.ne_zero))), tors⟩

lemma perform_absolute [HComparisonTheorem] :
    (perform s).Absolute := by
  intros _ _ _ _
  exact Arch.absolute ..

end OAI.NumberTheory.Transcendence.MixedTate.MT

namespace OAI.NumberTheory.Transcendence.MixedTate
open MT DAgm MumfordTate Groups

theorem MTGeo.assemblyStep [ArchTheory] : MTGeo := by
  refine RSys.Pred.generate_le ?_ (RSys.Pred.tensorClosed_generate _)
  rintro _ _ _ _ ⟨_, _, r, rfl⟩
  exact .dual (r.hsys_geometric .qbar_of_alg)

theorem MTTate.assemblyStep [ArchTateTheory] : MTTate := by
  let s := algebraMap qbar ℂ
  have i := Folio.iso Arch.one.some.symm s
  have h : IsMixedTate (TMatrix.tate 1).toSys :=
    tensorClosed_isMixedTate.iso (isMixedTate_of_isMT (.line 1) (Arch.frames 0 (Qpos qbar 1) s)) i
  rw [TMatrix.tate_toSys, RSys.linePow_one] at h
  exact h

theorem MTLogs.assemblyStep [ArchTheory] (h : Example.KummerFrames) : MTLogs := by
  intro z hz
  let s := algebraMap qbar ℂ
  let u : qbarˣ := Units.mk0 ⟨Complex.exp z, (mem_logSpace _).mp hz⟩ (fun e => Complex.exp_ne_zero z (congrArg Subtype.val e))
  exact tensorClosed_isMixedTate.iso
    (isMixedTate_of_isMT (kummer_isMT u) (Arch.frames 0 (kummerObject u) s))
    (Arch.kummer_iso s h u z rfl)

end OAI.NumberTheory.Transcendence.MixedTate
