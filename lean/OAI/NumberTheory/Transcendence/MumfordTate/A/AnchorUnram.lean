module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Common
public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorSearch
public import OAI.NumberTheory.Transcendence.Geo.Spread.Models
public import OAI.NumberTheory.Transcendence.Eff.Localization
public import OAI.NumberTheory.Transcendence.MumfordTate.H.Inertia
public import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc

/-!
# Effective unramifiedness threshold

By spread and search we can find good models of proper anchors.
This gives an effective threshold at which all prime-to-p
Galois actions are unramified. Using joint extraction, we
also get such thresholds for general systems from period data.
-/

@[expose] public noncomputable section

open Matrix AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.Anchor

open Deep Groups MumfordTate Spread Arith.Local

/-! ## Models -/

def GoodModel (X : Cell (SchFT ℚ)) (n : ℕ) : Prop :=
  ∃ M : SCell (AwayFactorial n),
    (∀ j, Smooth (M.obj.X j).π ∧ IsProjective (M.obj.X j).π) ∧
    Nonempty (X ≅ M.obj.bch (Sp.map (awayToRat n)))

set_option backward.isDefEq.respectTransparency false in
lemma exists_goodModel [BasicFacts.{0}] [CellEnum]
    (X : Cell (SchFT ℚ)) (h : ∀ j, Smooth (X.X j).π ∧ IsProjective (X.X j).π) :
    ∃ n, GoodModel X n := by
  obtain ⟨n,M,hM⟩ := (cell_descends_rat X (@Smooth ⊓ @IsProjective) h).exists
  obtain ⟨M,rfl⟩ := SCell.surj M
  exact ⟨n,M,hM⟩

@[effect] lemma away : Can (INPUT n : ℕ,
    enumRing (AwayFactorial n) ∧ₑ getE (awayToRat n)) := by
  unfold awayToRat AwayFactorial
  eff

lemma can_model [BasicFacts.{0}] [CellAPI] [GeomAPI] [SchAPI] : Can (
    ECELL ℚ X, ALL _ : ∀ j, Smooth (X.X j).π ∧ IsProjective (X.X j).π,
      FIND n, GoodModel X n) := by
  eff_intro' X h
  eff_search
  · exact exists_goodModel X h
  · eff
  unfold GoodModel
  eff

lemma integral {p : Nat.Primes} {n : ℕ} (h : n.factorial < p.val)
    (φ : ℚ →+* Qpbar p) (x : AwayFactorial n) :
    ‖φ (awayToRat n x)‖ ≤ 1 := by
  have hu : IsUnit (algebraMap ℤ ℤ_[p] (n.factorial : ℤ)) := by
    rw [map_natCast, PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact p.property.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.factorial_pos n) h)
  let f := IsLocalization.Away.lift (n.factorial : ℤ)
    (S := AwayFactorial n) hu
  have : φ.comp (awayToRat n) = ((algebraMap ℚ_[p] (Qpbar p)).comp
      (algebraMap ℤ_[p] ℚ_[p])).comp f :=
    IsLocalization.ringHom_ext (Submonoid.powers (n.factorial : ℤ)) (Subsingleton.elim ..)
  rw [← RingHom.comp_apply, this, RingHom.comp_apply, RingHom.comp_apply, norm_algebraMap']
  exact (f x).property

variable [EtCellPBC.{0}] [SmoothGeneric] [ArtinKit]

lemma ProperAnchor_unram (a : ProperAnchor)
    {n : ℕ} (h : GoodModel a.cell.obj n)
    {p : Nat.Primes} (hp : n.factorial < p.val)
    {ℓ : Nat.Primes} (hl : p.val ≠ ℓ.val)
    (ι : qbar →+* Qpbar p) {σ : GQp p} (hi : σ ∈ inertia p) :
    a.cell.obj.etTrans ℓ (resQ ι σ) a.frame.b a.frame.b = 1 := by
  obtain ⟨M,hM,⟨e⟩⟩ := h
  have hf := (Cell.Along.isCart_id a.cell.obj).cast Sp.map_id.symm
  have hs : LandsIn (algebraMap ℚ ℂ) qbar := .rat
  have ht (x : ℚ) : resQ ι σ (hs.lift x) = hs.lift x := by
    simp
  let φ := ι.comp hs.lift
  have trivial : (a.cell.obj.geomAlong (resQ ι σ) ht).pullET ℓ a.i = LinearMap.id := by
    refine hf.pullET_act_model ℓ a.i ((M.obj.isCart_bc _).lcomp e.hom)
      (fun j => by have := (hM j).2; exact IsProjective.isProper _) (fun j => (hM j).1)
      (fun j => by have := (a.terms j).2; exact IsProjective.isProper _)
      φ ι (fun _ => rfl) (integral hp φ) hi hl ?_
      (fun x => (resQ_apply ι _ _).symm) (Cell.geom_comp _ ht)
    intro x
    rw [show φ x = (x : Qpbar p) by simp, map_ratCast]
  have he := a.cell.obj.expresses_etTrans ℓ hs hs ht a.frame.b a.frame.b
  rw [trivial] at he
  exact Units.ext (he.unique (.one _)
    (a.frame.b.formsBasis.map_bc (a.cell.obj.isBC_geomEtLift ..)).linearIndependent)

variable {K : IntermediateField ℚ ℂ}

lemma anchor_unram (pp : PP) {a : ProperAnchor}
    {n : ℕ} (h : GoodModel a.cell.obj n)
    {p : Nat.Primes} (hp : n.factorial < p.val)
    {ℓ : Nat.Primes} (hl : p.val ≠ ℓ.val)
    {ι : qbar →+* Qpbar p} {g : GK K} (hi : g ∈ J.inertiaAt K ι) :
    (a.sys pp K).rho ℓ g = 1 := by
  obtain ⟨σ,hi,hg⟩ := hi
  change _ = g.val at hg
  rw [ProperAnchor.sys, RSys.base_rho, Cell.Frames.anchor, RSys.sum_rho, RSys.dual_rho,
    Cell.Frames.sys_rho, Cell.etTransC]
  refine Eq.trans (congrArg glSum (show (_,_) = (1,1) from Prod.ext ?_ ?_)) (map_one _)
  · change GeneralLinearGroup.map _ (a.cell.obj.etTrans ℓ g.val _ _) = 1
    rw [← hg, ProperAnchor_unram a h hp hl ι hi, map_one]
  · change glDual _ = _
    refine Eq.trans (congrArg glDual ?_) (map_one _)
    ext ⟨⟩ ⟨⟩
    rw [tateSys_rho_apply]
    have ht := cycQ_inertia ι hi hl
    rw [hg] at ht
    simp [ht]

variable {m : Type} [DecidableEq m] [Fintype m]

lemma Extractor.Ok.unram {pp : PP} {e : Extractor m} {X : Sys K m} (h : e.Ok pp X)
    {n : ℕ} (ha : GoodModel e.anchor.cell.obj n)
    {ρ : GK K →* GL m ZHat} (hρ : ∀ p g, X.rho p g = realize ρ p g)
    {p : Nat.Primes} (hp : n.factorial < p.val) :
    J.UnramifiedAt ρ p := by
  intro ℓ hl
  apply iSup_le
  intro ι g hi
  have ht := h _ _ (X.T_mem_joint _ (.et ℓ g))
  rw [← RSys.rho, ← RSys.rho, anchor_unram pp ha hp (fun c => hl (Subtype.ext c.symm)) hi] at ht
  have ht' := h 1 1 ((X.joint _).one_mem)
  have he := Units.ext (ht.trans ht'.symm)
  rw [hρ] at he
  have he' : GeneralLinearGroup.map (stdEmbInt ℓ) (J.localRep ρ ℓ g) =
      GeneralLinearGroup.map (stdEmbInt ℓ) 1 := he.trans (map_one _).symm
  change J.localRep ρ ℓ g = 1
  ext i j
  exact stdEmbInt_injective _ (congrArg (fun z => z.val i j) he')

open scoped PeriodScope

lemma can_unram [CellAPI] [GeomAPI] [SchAPI] [BasicFacts.{0}] :
    Can (ENF K, EIX m, ALL (pp : PP) (X : Sys K m), INPUT e : Extractor m,
    ALL (_ : e.Ok pp X) (ρ : GK K →* GL m ZHat)
      (_ : ∀ p σ, X.rho p σ = realize ρ p σ),
      FIND b : ℕ, ∀ p : Nat.Primes, b < p.val → J.UnramifiedAt ρ p) := by
  eff_intro' K m pp X e h ρ hρ
  eff_obtain n hn := can_model _ e.anchor.terms
  · eff
  eff_use n.factorial
  · eff
  exact fun _ => h.unram hn hρ

end OAI.NumberTheory.Transcendence.Effective.Anchor
