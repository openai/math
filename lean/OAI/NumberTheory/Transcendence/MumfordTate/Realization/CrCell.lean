module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysDeRham
public import OAI.NumberTheory.Transcendence.Deep.Frob.Compat
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.CrDefs

/-! # Realizations and rational crystalline Frobenius -/

public section

open AlgebraicGeometry Matrix Module CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cell.Frames
open Groups MumfordTate Deep Arith.Local

variable [ArtinKit] [Geo.DRComparison] {pp : PP} [pp.Basic]
  {k : Type} [Field k] {s : k →+* ℂ}
  {X : Cell (SchFT k)} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
  (r : X.Frames s i n)
  (p : Nat.Primes) (ι : qbar →+* Qpbar p)

lemma cr_frobMatrix
    {Z : Cell (SchFT (Qpbar p))} {u : k →+* Qpbar p}
    {f : Along Z X (Sp.map u)} (hf : f.IsCart) (hu : (pEmbedAlg p ι).comp u = s)
    {G : Matrix n n (Qpbar p)}
    (h : pp.FrobMatrix (fun j => f.pullD i (r.d j)) (r.alongEt hf hu p) G) :
    (r.sys pp ⊥).InverseCrystalline p ι ∧
      ((r.sys pp ⊥).cr pPhi p ι).val = G.map (pEmbedAlg p ι) := by
  rw [← funext (along_d hf hu r)] at h
  rw [PP.FrobMatrix, ← pp.period_inv_val (r.along hf hu).d.formsBasis, ← pPeriod_alongEt] at h
  obtain ⟨C,hC,hφ⟩ := h
  let P := (r.sys pp ⊥).pp p ι
  have hp : ((r.pPeriod pp p ι)⁻¹).val.map (pEmbed p ι) = (P⁻¹).val := by
    unfold P
    rw [sys_pp, pPeriodC, ← map_inv]
    rfl
  have hc : C.map (crEmbed p ι) = (P⁻¹).val := by
    rw [← hp, ← hC]
    ext
    exact crEmbed_apply ..
  constructor
  · intro j k
    change (P⁻¹).val j k ∈ _
    rw [← hc]
    exact (crSubring_mem ..).mpr ⟨_,rfl⟩
  apply_fun (·.map (pEmbed p ι)) at hφ
  rw [Matrix.map_mul, hp] at hφ
  have e : (twist (pPhi p ι) P⁻¹).val = (P⁻¹).val * G.map (pEmbedAlg p ι) := by
    refine Eq.trans ?_ hφ
    ext j k
    change pPhi p ι ((P⁻¹).val j k) = _
    rw [← hc, Matrix.map_apply, pPhi_cr]
    exact crEmbed_apply ..
  rw [RSys.cr, Phi.over_bot, Units.val_mul, e, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

open Crys

lemma cr_rationalPhi
    {Y : Cell (SchFT ℚ_[p])} {v : k →+* ℚ_[p]}
    {g : Along Y X (Sp.map v)} (hg : g.IsCart)
    (hv : (pEmbedAlg p ι).comp ((algebraMap _ _).comp v) = s)
    {J : Type} [SmallCategory J] {A : Cell J} {D : J ⥤ SchFT ℤ_[p]}
    {a : Along Y (A.map D) (Sp.map (algebraMap ℤ_[p] ℚ_[p]))}
    {o : Op} (φ : pp.RationalPhi o a i)
    (d : Basis n ℚ_[p] (Y.HD i)) (hd : ∀ j, d j = g.pullD i (r.d j)) :
    (r.sys pp ⊥).InverseCrystalline p ι ∧
      ((r.sys pp ⊥).cr pPhi p ι).val =
        (LinearMap.toMatrix d d φ.φ).map ((pEmbedAlg p ι).comp (algebraMap _ _)) := by
  let u := algebraMap ℚ_[p] (Qpbar p)
  have hf := (Y.isCart_bc (Sp.map u)).comp' hg _ (Sp.map_comp u v).symm
  refine r.cr_frobMatrix p ι hf hv (G := (LinearMap.toMatrix d d φ.φ).map u) ?_
  simp_rw [Along.pullD_comp, ← hd]
  exact φ.matrix _ d _

theorem cr_charpoly_single
    {X : Cell (SchFT ℚ)} {s : ℚ →+* ℂ} (r : X.Frames s i n)
    (h : pp.Crystalline)
    (hp : 2 < p.val)
    {Y : Cell (SchFT ℚ_[p])} {g : Along Y X (Sp.map (algebraMap ℚ ℚ_[p]))} (hg : g.IsCart)
    {J : Type} [SmallCategory J] {j : J} {D : J ⥤ SchFT ℤ_[p]} (hD : Good D)
    {a : Along Y ((single j).map D) (Sp.map (algebraMap ℤ_[p] ℚ_[p]))} (ha : a.IsCart) :
    ∃ f : Polynomial ℚ,
      (∀ ι, ((r.sys pp ⊥).cr pPhi p ι).val.charpoly = f.map (algebraMap ℚ ℂ)) ∧
      ∀ z : ℂ, (f.map (algebraMap ℚ ℂ)).IsRoot z → ‖z‖^2 = (p.val : ℝ)^i := by
  obtain ⟨_,ho⟩ := h
  obtain ⟨φ⟩ := ho.rational hD ha i
  have hu : (stdEmb p).comp (algebraMap ℚ ℚ_[p]) = s := Subsingleton.elim ..
  obtain ⟨f,hf,hw⟩ := ho.pure hp hD ha φ (r.along hg hu).d
  refine ⟨f,fun ι => ?_,hw⟩
  rw [(r.cr_rationalPhi p ι hg (Subsingleton.elim ..) φ _ (along_d hg hu r)).2,
    Matrix.charpoly_map, ← hf, Polynomial.map_map]
  exact congrArg (f.map ·) (Subsingleton.elim ..)

end OAI.NumberTheory.Transcendence.Cell.Frames
