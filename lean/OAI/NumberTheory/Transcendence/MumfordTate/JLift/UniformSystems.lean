module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformPlace
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GeoNode
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysTheory
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysReduction
import OAI.NumberTheory.Transcendence.MumfordTate.H.AJGeomEtView
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.AdicTrans
import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
import OAI.NumberTheory.Transcendence.Groups.RSys.Sandwich

/-!
# Uniform unipotence for geometric systems
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

namespace Uniform
open CategoryTheory Limits AlgebraicGeometry Arith.Local
open Filter Topology Local

section
open Cell Cx Opposite

lemma cellular {C : Type*} [Category* C] (A : Cell C)
    {I : Type*} {l : Filter I}
    {P : I → Cᵒᵖ ⥤ Cx} (f : ∀ i, NatX (P i) (P i)) (n : ℤ)
    (h : ∀ j : A.ι, ∃ k, ∀ᶠ i in l, Killed (((f i).app (op (A.X j))).H (n - A.deg j)) k) :
    ∃ k, ∀ᶠ i in l, Killed ((A.cohNat (f i)).H n) k := by
  induction A using peelInduction with
  | base A =>
    exact ⟨0,Eventually.of_forall fun _ _ => (A.vanish (fun j => isEmptyElim j)).allEq ..⟩
  | peel A j hj ih =>
    obtain ⟨k,hk⟩ := ih (fun j => h j.val)
    obtain ⟨r,hr⟩ := h j
    let c := A.peel j hj
    refine ⟨k+r,?_⟩
    filter_upwards [hk,hr] with i hk hr
    let e := A.peelHEquiv (P i) j hj n
    have hb : Killed ((c.high.cohNat (f i)).H n) r :=
      hr.of_injective e.toAddMonoidHom e.injective (A.peelHEquiv_nat (f i) j hj)
    intro x
    rw [tdif_add]
    obtain ⟨y,hy⟩ := ((c.shortExact (P i)).exact_mid n
        (tdif ((A.cohNat (f i)).H n) k x)).mp (by
      rw [tdif_nat _ (square_H_apply (cohNat_naturality (f i) c.incl))]
      exact hk _)
    rw [← hy, ← tdif_nat _ (square_H_apply (cohNat_naturality (f i) c.proj)), hb, map_zero]
end

section
open Deep

lemma tower {p : ℕ} [Fact p.Prime] {A : ATower p} (f : A.Hom A) (k : ℕ)
    (h : ∀ a : ℕ, 1 ≤ a → Killed (f.f a) k) :
    Killed f.rat.toAddMonoidHom k := by
  have aux (m : ℕ) : ∃ g : A.Hom A,
      (∀ a x, g.f a x = tdif (f.f a) m x) ∧
      ∀ x, g.rat x = tdif f.rat.toAddMonoidHom m x := by
    induction m with
    | zero => exact ⟨.id _,fun _ _ => rfl,fun x => by rw [ATower.Hom.id_rat]; rfl⟩
    | succ m ih =>
      obtain ⟨g,hg,eq⟩ := ih
      refine ⟨f.comp g - g, fun a x => ?_, fun x => ?_⟩
      · change f.f a (g.f a x) - g.f a x = _
        rw [hg]; rfl
      · rw [ATower.Hom.sub_rat,ATower.Hom.comp_rat,LinearMap.sub_apply,
          LinearMap.comp_apply,eq]; rfl
  obtain ⟨g,hg,eq⟩ := aux k
  have e : g = 0 := by
    refine ATower.Hom.ext fun a x => ?_
    change g.f a x = 0
    cases a with
    | zero => simpa using A.kill 0 (g.f 0 x)
    | succ a => rw [hg]; exact h _ (by omega) _
  intro x
  rw [← eq,e,ATower.Hom.zero_rat]; rfl

end

variable {ℓ : Nat.Primes} (ι : qbar →+* Qpbar ℓ)

lemma fixRat (s : ℚ →+* qbar) (g : GQp ℓ) (a : ℚ) :
    resQ ι g (s a) = s a :=
  DFunLike.congr_fun (Subsingleton.elim ((resQ ι g).toRingHom.comp s) s) a

open Cell

lemma total [ProjectiveInertia] (s : ℚ →+* qbar)
    (A : Cell (SchFT ℚ)) (h : ∀ j, IsProjective (A.X j).π) (i : ℤ) :
    ∃ k, ∀ᶠ g in small ℓ, Killed
      (((A.geomAlong _ (fixRat ι s g.σ)).pullCet (ZMod (order g))).H i) k := by
  let c (g : Index ℓ) := geomCartNat _ (fixRat ι s g.σ)
  have H₀ : ∃ k, ∀ᶠ g in small ℓ, Killed
      ((A.cohNat (Et.viaPull (ZMod (order g)) (c g).toNat)).H i) k := by
    apply cellular
    intro j
    have := h j
    exact ProjectiveInertia.bound ι (A.X j) ((A.X j).cart (Sp.map s)).pb
      (fun g => ((c g).app _).hom)
      (fun g => geomCart_fac (h := fixRat ι s g.σ) ..) (fun g => ((c g).app _).over) _
  refine H₀.imp fun k hk => hk.mono fun g hg => ?_
  rw [geomAlong_eq]
  exact hg.of_injective _ (Cx.iso_qiso (A.cohMapIso _ _) i).1
    (Cx.square_H_apply (Along.pullCet_cartAlong _ A (c g)))

lemma nil {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    (f : Module.End F M) {k} (h : Killed f.toAddMonoidHom k) :
    IsNilpotent (f - 1) := by
  have e (m : ℕ) (x : M) : ((f-1)^m) x = tdif f.toAddMonoidHom m x := by
    induction m with
    | zero => rw [pow_zero]; rfl
    | succ m ih => rw [pow_succ', Module.End.mul_apply, ih]; rfl
  exact ⟨k, LinearMap.ext fun x => (e k x).trans (h x)⟩

open Deep
open Matrix Groups

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

lemma adic [ProjectiveInertia] [ArtinKit] (s : ℚ →+* ℂ)
    (A : Cell (SchFT ℚ)) (h : ∀ j, IsProjective (A.X j).π) (i : ℤ)
    (b : Module.Basis n ℚ (A.HB (Sp.pt s) ℚ i)) :
    ∃ H : OpenSubgroup (GQp ℓ), ∀ g ∈ H, g ∈ inertia ℓ →
      ∀ p : Nat.Primes, p ≠ ℓ → IsNilpotent ((A.etTrans p (resQ ι g) b b).val - 1) := by
  have hs : LandsIn s qbar := .rat
  obtain ⟨k,U,hU,hb⟩ := total ι hs.lift A h i
  obtain ⟨V,hV,e⟩ := (nhds_basis_clopen _).mem_iff.mp hU
  obtain ⟨H,hH⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hV.2 hV.1
  refine ⟨H,fun g hg hi p hp => ?_⟩
  have hz := fixRat ι hs.lift g
  have ht := tower ((A.geomAlong _ hz).pullEtTower p i) k
    (fun a ha => @hb ⟨g,hi,p,hp,a,ha⟩ (e (hH hg)))
  have hn := nil (A.qpTrans s s (resQ ι g) p i) (ht.of_injective
    (A.geomBETIso hs p i).toLinearMap.toAddMonoidHom (A.geomBETIso hs p i).injective
    (A.geomBETIso_qpTrans hs hs hz p i))
  rw [A.etTrans_eq_toMatrix hs hs hz p i]
  let φ := LinearMap.toMatrixAlgEquiv (A.castBasis _ i ℚ ℚ_[p] b)
  change IsNilpotent (φ _ - 1)
  rw [← map_one φ, ← map_sub]; exact hn.map φ

variable {K : IntermediateField ℚ ℂ}

lemma nil_iff {X : Sys K n} (h : X.Etale) (p : Nat.Primes) (σ : GK K) :
    IsNilpotent ((X.T (.et p σ)).val - 1) ↔ IsNilpotent ((X.rhoAdic p σ).val - 1) := by
  let f : Matrix n n ℚ_[p] →+* Matrix n n ℂ := (stdEmb p).mapMatrix
  rw [RSys.T_et, ← h.map_rhoAdic]
  change IsNilpotent (f _ - _) ↔ _
  have hf : Function.Injective f :=
    fun _ _ e => Matrix.ext fun i j => (stdEmb p).injective (congrArg (· i j) e)
  rw [← map_one f, ← map_sub]
  refine ⟨?_,fun h => h.map _⟩
  rintro ⟨k,hk⟩
  exact ⟨k, hf (by rw [map_pow,hk,map_zero])⟩

lemma transfer {X : Sys K n} {Y : Sys K m}
    (hx : X.Etale) (hy : Y.Etale) {a : ℤ}
    (hs : X.Subquotient (Y.tateTwist (tateSys.base bot_le) a))
    {p : Nat.Primes} (hp : p ≠ ℓ) (g : localGal K ι) (hg : g.val ∈ inertia ℓ)
    (hu : IsNilpotent ((Y.rhoAdic p (resK K ι g)).val - 1)) :
    IsNilpotent ((X.rhoAdic p (resK K ι g)).val - 1) := by
  let i : RI K := .et p (resK K ι g)
  have ht : (tateSys.base bot_le).T i = 1 := by
    refine Units.ext (Matrix.ext fun ⟨⟩ ⟨⟩ => ?_)
    change stdEmb p (cycQ p (resQ ι g.val)).val = 1
    rw [cycQ_inertia ι hg (fun h => hp (Subtype.ext h.symm))]
    simp
  obtain ⟨k,hk⟩ := (nil_iff hy _ _).mpr hu
  refine (nil_iff hx _ _).mp ⟨k, hs.op_eq (.pow (.sub (.T i) .one) k) .zero ?_⟩
  rw [RSys.tateTwist_T, ht, map_one, _root_.one_zpow, one_smul]
  exact hk

lemma finalBound [ProjectiveInertia] [SysTheory] [FrameRule.Reduction]
    (pp : PP) [pp.Model] [NumberField K] (X : Sys K n) (hx : Geometric pp K X) :
    UniformUnipotent X := by
  obtain ⟨A,i,a,h,m,r,hs⟩ := hx.proper_source
  intro ℓ ι
  obtain ⟨H,hH⟩ := adic ι _ A (fun j => (h j).2) i r.b
  refine ⟨H,H.isOpen',fun p hp g hg hi =>
    transfer ι hx.etale (r.sys_etale pp .rat .rat) hs hp g hi ?_⟩
  rw [Frames.sys_rhoAdic]
  exact hH g.val hg hi p hp

end Uniform

public theorem SupplyUniform.assemblyStep [Uniform.ProjectiveInertia] [SysTheory]
    [FrameRule.Reduction] : SupplyUniform := by
  intro pp _ K _ n _ _ X
  exact Uniform.finalBound pp X

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
