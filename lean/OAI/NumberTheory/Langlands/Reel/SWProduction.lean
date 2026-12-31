module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Acquire
public import OAI.NumberTheory.Langlands.BlochKato.Producers
public import OAI.NumberTheory.Langlands.Reel.Matched.SWPass
public import OAI.NumberTheory.Langlands.Reel.LinkShrink
public import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.LFieldNormal
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.Param.Factors
import OAI.NumberTheory.Langlands.FRep.Localization
import OAI.NumberTheory.Langlands.SelmerRestriction

/-!
# Field enlargement and SW production

First over F match the Satake lift, time-trivial upon weight twist;
so its compact character descends to a compact Lie quotient. After
restriction to a sufficiently deep open the character stays linked:
pulled back from a connected quotient. It is still the Satake lift,
hence still gives a simple parameter on the compact mask by strong
irreducibility. Acquire its agreement there and use the director's
single-cut SW production on the restricted nonsplit extension.
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.Reel

open GlobalLanglandsGroup GaloisReciprocity BlochKato

variable [PeriodRings]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {X : FRep (QpBar ℓ) (AbsGal F)} {P : Param (ZF K e)}

private lemma nonconst [SatakeAPI K] (gx : X.Geometric) (sx : X.Simple)
    (nx : ¬ X.Iso 1) (h : Satake ι X P) (s : P.Simple) (t : P.TimeTrivial) :
    ∃ g, (fieldMask.compact e P).char g ≠ (fieldMask.compact e P).char 1 := by
  by_contra! c
  have cn (g) : P.char g = P.char 1 := by
    obtain ⟨a,k⟩ := g
    rw [t a k]
    obtain ⟨g,rfl⟩ := (fieldMask.toKF K e).surjective k
    have d : P.char (1,fieldMask.toKF K e g) = P.char (1,fieldMask.toKF K e 1) := c g
    rwa [map_one] at d
  have eq : P = P.dim • (1 : Param (ZF K e)) := by
    ext g
    rw [cn g, Param.char_nsmul]; simp
  have lt : (1 : Param (ZF K e)) ≤ P := by
    rw [eq]; exact le_self_nsmul zero_le s.dim_pos.ne'
  have one := (Param.simple_one.le_simple s).mp lt
  rw [← one] at h
  exact nx (h.left_unique (Satake.one ..) gx.isContinuous FRep.isContinuous_one
    sx.semisimple FRep.semisimple_one)

variable {w : ℤ}
    [GeoAPI] [Stabilizers K] [StabProjection K] [PrimeDistribution K]
    [SatakeAPI K] [Weak K] [Acquire K] [LiftAPI K]

private lemma after (stk : Stock K) (st : Studio)
    {M : GField} (me : M.U = fieldMask e) (qi : GField.qi ≤ M)
    (gx : X.Geometric) (sx : X.Simple) (nx : ¬ X.Iso 1)
    (h : Satake ι X P) (wt : P.HasWeight w) (we : 0 ≤ w)
    (lnk : Linked (fieldMask.compact e P).char)
    (c : X.Z1) (ex : c.extension.Geometric) (nz : X.mkH1 c ≠ 0)
    (O : Origins K) :
    ∃ B : Movie K X.dim 1, B.SW ∧ B.Produced O ∧ B.D.ℓ.val = ℓ ∧ B.τ.w = -w := by
  have wx := (h.hasWeight_iff w).mp wt
  have L := Weak.lift K e ι gx
  have s := L.simple_iff.mpr sx
  have t := L.timeTrivial wx
  rw [h.aut_eq] at s t
  exact (Acquire.matched gx sx wx h s t).sw_movie stk st me qi (by omega) (fun hw =>
    ⟨nonconst gx sx nx h s (by simpa [show w = 0 by omega] using t),lnk⟩)
    rfl gx sx nx c ex nz O

theorem swProducer [ComponentArtin K] (stk : Stock K) (st : Studio) :
    SWProducer K := by
  intro O p pp F fF nF X ι w gx wx we strong c ex nz
  let e := ClosureHom.of (algebraMap ℚ F)
  have sx : X.Simple := by simpa using (strong (.id F)).1
  have lx := Weak.lift K e ι gx
  let P := aut K e ι X
  have h : Satake ι X P := lx.satake
  have m := Acquire.matched gx sx wx h (lx.simple_iff.mpr sx) (lx.timeTrivial wx)
  obtain ⟨L,lnk⟩ := linked_shrink m.simple
  let M := (LField.of e).normal ⊔ (L ⊔ GField.qi)
  have qi : GField.qi ≤ M := le_sup_right.trans le_sup_right
  have leL : fieldMask M.base ≤ L.U := LField.U_le.mpr
    (GField.toLField_le.mpr (le_sup_left.trans le_sup_right))
  have leF : LField.of e ≤ M.toLField := LField.normal_le.mp le_sup_left
  have leE : fieldMask M.base ≤ fieldMask e := by
    have d := LField.U_le.mpr leF
    rwa [LField.U_of] at d
  let a := MotionArc.incl K _ (LField.map_comp leF)
  have l : Linked (fieldMask.compact M.base (P.comp a.map)).char := by
    have eq : (fieldMask.compact M.base (P.comp a.map)).char =
        fun g : galMask K (fieldMask M.base) => (fieldMask.compact e P).char ⟨g,leE g.property⟩ := by
      funext g
      change P.char (1,a.mapK (fieldMask.toKF K M.base g)) = P.char (1,fieldMask.toKF K e _)
      apply congrArg P.char
      congr 1
      apply Subtype.ext
      simp [a]
    rw [eq]; exact lnk _ leL leE
  have wp : (P.comp a.map).HasWeight w := by
    rw [Param.HasWeight, ← Param.comp_twist P _ a.map (fun _ => rfl)]
    exact Param.Unitary.comp ((h.hasWeight_iff w).mpr wx) _
  refine after stk st ?_ qi (gx.galRes a.f) (strong a.f).1 (strong a.f).2
    (h.res gx.finitelyRamified a) wp we l (X.galResZ1 a.f c) (ex.galRes a.f) ?_ O
  · rfl
  · have i := X.injective_resH1 a.f.galMap.toMonoidHom a.f.galMap.continuous
    exact (i.ne_iff' (map_zero _)).mpr nz

end OAI.NumberTheory.Langlands.Reel
