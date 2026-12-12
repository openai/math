module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactValid

/-!
# Lifts on subjourneys
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH

open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)


open AlgebraicGeometry MeasureET ArithKit Site Deep

local notation "ih" => algebraMap ℤ ZHat

variable {B : L.Base} {pp : PP}
  {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {K : IntermediateField ℚ ℂ} [NumberField K]
  {J : Journey B m} {J' : Journey B n}
  {A : Lift B m} {D : Lift B n}

def Journey.Liftable [EtaleAnFacts] (pp : PP) (J : Journey B m) : Prop :=
  ∃ A : Lift B m, A.Valid pp J

section Compress
omit [DecidableEq n]
variable {R : Type} [CommRing R]
  {b : Matrix n m R} {c : Matrix m n R}
  {X Y : Matrix n n R} {U : Matrix m m R}

lemma compress {b : Matrix n m R} {c : Matrix m n R} (s : c * b = 1)
    (h : X * b = b * U) : c * X * b = U := by
  rw [Matrix.mul_assoc,h, ← Matrix.mul_assoc, s, Matrix.one_mul]

def Preserves (b : Matrix n m R) (c : Matrix m n R) (X : Matrix n n R) : Prop :=
  X * b = b * (c * X * b)

lemma preserves (s : c * b = 1) (h : X * b = b * U) : Preserves b c X := by
  rw [Preserves, compress s h]
  exact h

omit [DecidableEq m]

lemma Preserves.compress_mul (h : Preserves b c Y) (X : Matrix n n R) :
    c * (X * Y) * b = (c * X * b) * (c * Y * b) := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc, h, ← Matrix.mul_assoc]

lemma Preserves.mul (k : Preserves b c X) (h : Preserves b c Y) :
    Preserves b c (X * Y) := by
  rw [Preserves, h.compress_mul, Matrix.mul_assoc, h, ← Matrix.mul_assoc, k, Matrix.mul_assoc]

end Compress

namespace Journey

variable [RealizationKit]

theorem Liftable.sub [Cover.Clopen] [pp.Comparing] (u : J'.Liftable pp)
    (t : J.Travels) (t' : J'.Travels)
    {f : Strand B m n} (h : f.Connects J J') (s : f.Split) :
    J.Liftable pp := by
  obtain ⟨D,d⟩ := u
  obtain ⟨g,sb,sd⟩ := s
  choose X x per morph using fun (K : IntermediateField ℚ ℂ) [NumberField K] (r hx) =>
    recovers_sub (d.geo K r hx) (rat_integral f.b) (rat_ev f.d hx) (Ω := J.P r)
      (by rw [d.period, h]) (minj_of_leftInverse (cast_left sb _))
      (minj_of_leftInverse (cast_left sd _))
  have gal (K : IntermediateField ℚ ℂ) [NumberField K] (r hx σ ℓ) :
      (D.rho (Return.loop r hx σ)).val.map (ZHat.std ℓ) * f.b.map ic =
        f.b.map ic * ((X K r hx).rho ℓ σ).val := by
    rw [d.realize]
    exact ((morph K r hx).comm (.et ℓ σ)).symm
  have an (p) :
      (D.rho (arch B p)).val * f.b.map ih = f.b.map ih * (J.mon p).map ih := by
    rw [d.arch, ← Matrix.map_mul, ← Matrix.map_mul, h.mon t t']
  let M (k : Γ B) := g.b.map ih * (D.rho k).val * f.b.map ih
  have mc : Continuous M :=
    (continuous_const.matrix_mul d.continuous).matrix_mul continuous_const
  have inv (k) : Preserves (f.b.map ih) (g.b.map ih) (D.rho k).val := by
    revert k
    refine arithmetic_induction _ (isClosed_eq (d.continuous.matrix_mul continuous_const)
      (continuous_const.matrix_mul mc)) ?_ (fun p => preserves (cast_left sb _) (an p)) ?_
    · intro k l hk hl
      rw [_root_.map_mul]
      exact hk.mul hl
    · intro σ
      rw [Preserves]
      refine ZHat.matrix_eq_of_std fun ℓ => ?_
      simp only [Matrix.map_mul,icast]
      exact preserves (cast_left sb _) (gal ..)
  let mon : Γ B →* Matrix m m ZHat :=
    { toFun := M
      map_one' := by
        dsimp only [M]
        rw [map_one, Units.val_one, Matrix.mul_one]
        exact cast_left sb _
      map_mul' := fun k l => by
        dsimp only [M]
        rw [_root_.map_mul]
        exact (inv l).compress_mul _ }
  refine ⟨⟨mon.toHomUnits, X⟩, ZHat.continuous_gl_iff.mpr mc,
    fun p => compress (cast_left sb _) (an p), x, per, fun K _ r hx σ ℓ =>
      RSys.rhoAdic_eq_of_map _ (Units.ext ?_)⟩
  change (M _).map (ZHat.std ℓ) = _
  dsimp only [M]
  rw [Matrix.map_mul, Matrix.map_mul, icast, icast]
  exact compress (cast_left sb _) (gal ..)

variable {ι : Type} {d : ι → Type} [Fintype ι] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
  {S : ∀ i, Journey B (d i)}

lemma liftable_iSum [DecidableEq ι] (u : ∀ i, (S i).Liftable pp) :
    (iSum S).Liftable pp := by
  choose D v using u
  refine ⟨⟨glBlock.comp (MonoidHom.pi fun i => (D i).rho),
    fun K _ r hx => RSys.iSum fun i => (D i).fiber K r hx⟩,
    continuous_glBlock.comp (continuous_pi fun i => (v i).cont),
    ?_, fun K _ _ _ => (sysRule pp K).closed.iSum (fun i => (v i).geo ..), ?_, ?_⟩
  · intro p
    change (glBlock (fun i => (D i).rho (arch B p))).val =
      (blockDiagonal' (fun i => (S i).mon p)).map ih
    rw [glBlock_val,blockDiagonal'_map _ _ (map_zero _)]
    exact congrArg blockDiagonal' (funext fun i => (v i).arch p)
  · intro K _ r hx
    exact congrArg glBlock (funext fun i => (v i).period ..)
  · intro K _ r hx σ ℓ
    apply RSys.rhoAdic_eq_of_map
    change GeneralLinearGroup.map (ZHat.std ℓ) (glBlock (d := d) _) = glBlock _
    rw [map_glBlock]
    exact congrArg glBlock (funext fun i => Units.ext ((v i).realize ..))

lemma liftable_many [Cover.Clopen] [pp.Comparing]
    (u : ∀ i, (S i).Liftable pp)
    (t : J.Travels) (s : ∀ i, (S i).Travels)
    {f : ∀ i, Strand B m (d i)} (h : ∀ i, (f i).Connects J (S i)) (sp : SplitMany f) :
    J.Liftable pp := by
  classical
  exact (liftable_iSum u).sub t (travels_iSum s) (connects_iSum h) sp.split

end Journey
end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
