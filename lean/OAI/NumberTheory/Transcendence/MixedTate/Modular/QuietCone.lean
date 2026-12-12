module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.EisensteinSymbol
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.KummerTransfer
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Cancellation
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Tri

/-!
# Quiet cones

Triviality of gauge action on cones from a shifted affine curve to
a Tate power implies triviality on the cones needed in our construction,
by twist cancellation.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Zeta

open Elliptic Kernel
open Cell hiding castB pullB crossB unitB pullBIso
open DAgm
open MT

abbrev powers (m) := loc.obj (Tpow ℚ m)

variable [HBFinite] {g : Gauge sQ} {A B : Mot}

def Quiet (g : Gauge sQ) (Z : Mot) : Prop :=
  ∀ i x, actB g.toBaseGauge Z i x = x

def QuietCone (g : Gauge sQ) (A B : Mot) : Prop :=
  ∀ ⦃Z⦄, TVert A B Z → Quiet g Z

lemma QuietCone.of_shift (n : ℤ) (h : QuietCone g (A⟦n⟧) (B⟦n⟧)) :
    QuietCone g A B := by
  intro Z tri i x
  obtain ⟨y,rfl⟩ := (Z.shiftB sQ ℂ (rfl : n+i=n+i)).surjective x
  rw [← shiftB_actB, h (tri.shift n)]

lemma Quiet.iso [BettiDescent] (h : Quiet g A) (e : A ≅ B) : Quiet g B := by
  intro i x
  apply (DAgm.pullB_bijective sQ ℂ i e.hom).injective
  rw [← actB_pullB, h]

lemma QuietCone.iso (h : QuietCone g A B) {C D} (e : A ≅ C) (f : B ≅ D) :
    QuietCone g C D :=
  fun _ t => h (t.transport e.symm f.symm (.refl _))

lemma Quiet.tensor [KunB] (h : Quiet g A) (hg : g.chi = 1) :
    Quiet g (tauM ⊗ A) := by
  intro i x
  obtain ⟨y,rfl⟩ := (tauGen.twist ℂ A (show 2 + (i-2)=i by omega)).surjective x
  rw [BasedB.twist_apply, actB_crossB, h, tauGen.act, hg, one_pow, one_smul]

section
variable [DAK.TwistCancel] [BettiDescent] [KunB]

lemma QuietCone.twist {V : Cell (SmFT ℚ)} (hv : V.AllAffine) {n : ℕ}
    (hg : g.chi = 1) (h : QuietCone g (loc.obj V) (powers n)) :
    QuietCone g (tauM ⊗ loc.obj V) (powers (n+1)) := by
  rintro Z ⟨f,_,t⟩
  obtain ⟨f,rfl⟩ := (DAK.TwistCancel.cancel hv n).surjective f
  obtain ⟨Z',a,s⟩ := tcone f
  refine ((h s.vert).tensor hg).iso ?_
  exact ((triangulated_pairs (tensorLeft tauM) s).cone_iso t (.refl _) (.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)).some

end

variable {M : ℕ} (X : Model M)

omit [HBFinite] in
private lemma root_affine (k) : (rootM X k).cell.AllAffine := by
  induction k with
  | zero =>
    have : IsAffine X.Y'.X := inferInstanceAs (IsAffine X.Y.X)
    exact allAffine_single X.Y'
  | succ k ih => exact (allAffine_T ℚ).tensor ih

lemma QuietCone.inflate [DAK.TwistCancel] [BettiDescent] [KunB]
    (hg : g.chi = 1) {n : ℕ} {i : ℤ}
    (h : QuietCone g ((ms X.Y')⟦i⟧) (powers n)) (k : ℕ) :
    QuietCone g ((rootM X k)⟦i⟧) (powers (n+k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    exact (QuietCone.twist ((root_affine X k).shift i) hg ih).iso
      (DAgm.tensorShiftRight tauM (rootM X k) i) (Iso.refl _)

/-- Reassociation of Tate powers. -/
def powersIso (a : ℕ) : ∀ b, powers b ⊗ powers a ≅ powers (a+b)
  | 0 => λ_ _
  | b+1 => (α_ tauM (powers b) (powers a)) ≪≫ ((Iso.refl _) ⊗ᵢ powersIso a b)

def torIso : ∀ m, ((torM m)⟦mid m⟧) ≅ powers (m+1)
  | 0 => (ρ_ tauM).symm
  | m+1 =>
    have e : mid (m+1) = 1 + mid m := (mid_step m).symm
    (eqToIso (congrArg (fun i => (torM (m+1))⟦i⟧) e)) ≪≫
      (DAgm.tensorShift (torM 0) (torM m) 1 (mid m)).symm ≪≫
      ((Iso.refl tauM) ⊗ᵢ torIso m)

def bodyIso (m) : ((body m)⟦top m⟧) ≅ powers (m+2+m) :=
  (DAgm.tensorShift (torM m) (torM m) (mid m) (mid m)).symm ≪≫
    (torIso m ⊗ᵢ torIso m) ≪≫ powersIso _ _ ≪≫ eqToIso (congrArg powers (by omega))

/-- Quietness in the range needed at weight `m`. -/
def Light (m : ℕ) (g : Gauge sQ) : Prop :=
  QuietCone g ((ms X.Y')⟦top m⟧) (powers (m+2))

lemma Light.body [DAK.TwistCancel] [BettiDescent] [KunB] {m}
    (h : Light X m g) (hg : g.chi = 1) :
    QuietCone g (rootM X m) (Zeta.body m) :=
  QuietCone.of_shift (top m)
    ((QuietCone.inflate X hg h m).iso (.refl _) (bodyIso m).symm)

end OAI.NumberTheory.Transcendence.MixedTate.Zeta
