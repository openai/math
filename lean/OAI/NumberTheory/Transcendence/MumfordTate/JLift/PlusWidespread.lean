module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PlusTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorJet
public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorUnram
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.CrSpread
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateCr
import OAI.NumberTheory.Transcendence.MumfordTate.Padic.CrClosed

/-!
# Effective good primes

The unramified threshold is a slight variant of AnchorUnram.
The crystalline one comes from spreading a proper anchor over
the integers away from some factorial (a model we can find),
like CrSpread; this gives inverse-crystalline periods for the
anchor at good primes. We also compute, as in AnchorJet, an
expression of the input system's periods (both ways) in terms
of these periods, a Tate period denominator, and algebraic
coefficients. It holds also on the p-adic side, and at primes
where the algebraic coefficients are unramified, this gives
crystalline periods for the system.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus

open Matrix Deep Arith.Local Groups Effective Anchor
open scoped PeriodScope

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {n : Type} [DecidableEq n] [Fintype n]

/-! ## Unramified -/

omit [NumberField K] in
lemma unram [EtCellPBC.{0}] [SmoothGeneric] [ArtinKit]
    {pp : PP} {e : Extractor n} {X : Sys K n} (h : e.Ok pp X)
    {m : ℕ} (ha : GoodModel e.anchor.cell.obj m)
    {p ℓ : Nat.Primes} (hne : p ≠ ℓ) (hl : m.factorial < ℓ.val)
    (ι : qbar →+* Qpbar ℓ) (g : GK K) (hg : g ∈ J.inertiaAt K ι) :
    X.rhoAdic p g = 1 := by
  have ht := h _ _ (X.T_mem_joint _ (.et p g))
  rw [← RSys.rho, ← RSys.rho, anchor_unram pp ha hl (fun c => hne (Subtype.ext c.symm)) hg] at ht
  have ht' := h 1 1 ((X.joint _).one_mem)
  apply RSys.rhoAdic_eq_of_map
  rw [map_one]
  exact Units.ext (ht'.trans ht.symm)

/-! ## Crystalline -/

open Spread AlgebraicGeometry CategoryTheory

-- Explicit version of Spread.cell_models.
lemma cell_model {X : Cell (SchFT ℚ)} {m : ℕ} (h : GoodModel X m)
    {p : Nat.Primes} (hp : m.factorial < p.val) :
    ∃ M : Cell (SchFT ℤ_[p]),
      (∀ j, Smooth (M.X j).π ∧ IsProjective (M.X j).π) ∧
      Nonempty (X.bch (Sp.map (algebraMap ℚ ℚ_[p])) ≅
        M.bch (Sp.map (algebraMap ℤ_[p] ℚ_[p]))) := by
  obtain ⟨Y, hY, ⟨e⟩⟩ := h
  have hu : IsUnit (algebraMap ℤ ℤ_[p] (m.factorial : ℤ)) := by
    rw [map_natCast, PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact p.property.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.factorial_pos m) hp)
  let g : AwayFactorial m →+* ℤ_[p] := IsLocalization.Away.lift _ hu
  have sq : Sp.map (algebraMap ℚ ℚ_[p]) ≫ Sp.map (awayToRat m) =
      Sp.map (algebraMap ℤ_[p] ℚ_[p]) ≫ Sp.map g := by
    rw [← Sp.map_comp, ← Sp.map_comp]
    exact congrArg Sp.map (IsLocalization.ringHom_ext
      (Submonoid.powers (m.factorial : ℤ)) (Subsingleton.elim _ _))
  refine ⟨Y.obj.bch (Sp.map g), ?_, ⟨?_⟩⟩
  · intro j
    have pullback := ((Y.obj.X j).cart (Sp.map g)).pb
    exact ⟨MorphismProperty.of_isPullback (P := @Smooth) pullback (hY j).1,
      IsProjective.of_isPullback pullback (hY j).2⟩
  · exact (Cell.mapFunctor (SFT.baseChangeFunctor _)).mapIso e ≪≫
      Y.obj.bchCompIso _ _ _ sq ≪≫ (Y.obj.bchCompIso _ _ _ rfl).symm

-- As in eventually_inverseCrystalline in CrSpread.
omit [NumberField K] in
lemma anchor_cr [ArtinKit] [Geo.DRComparison]
    {pp : PP} [pp.Basic] (hc : pp.Crystalline)
    {a : ProperAnchor} {m : ℕ} (h : GoodModel a.cell.obj m)
    {p : Nat.Primes} (hp : m.factorial < p.val) (ι) :
    (a.sys pp K).InverseCrystalline p ι := by
  rw [ProperAnchor.sys, RSys.inverseCrystalline_base, Cell.Frames.anchor]
  refine .sum ?_ (tateSys_crystalline ..).dualInverse
  obtain ⟨_,ho⟩ := hc
  obtain ⟨M,hM,⟨e⟩⟩ := cell_model h hp
  obtain ⟨_,_,_,hD,_,⟨e'⟩⟩ := M.exists_map_good hM
  have ha := ((M.isCart_bc _).lcomp e.hom).rcomp e'.inv
  obtain ⟨φ⟩ := ho.rational hD ha a.i
  have hu : (stdEmb p).comp (algebraMap ℚ ℚ_[p]) = algebraMap ℚ ℂ := Subsingleton.elim ..
  exact (a.frame.cr_rationalPhi p ι (a.cell.obj.isCart_bc _) (Subsingleton.elim ..)
    φ _ (Cell.Frames.along_d (a.cell.obj.isCart_bc _) hu a.frame)).1

lemma crystalline {pp : PP} [Rich pp] {X : Sys K n}
    (hx : Geometric pp K X) (hd : X.IsDeRham)
    {a : ProperAnchor} {N : ℕ} {f : Jet.Polys n a.idx}
    (h : Jet.Expresses N f X.P (a.sys pp K).P)
    {p : Nat.Primes} {ι} (ha : (a.sys pp K).InverseCrystalline p ι)
    (hc : ∀ i j, j ∈ (f i).support →
      algebraMap qbar ℂ ((f i).coeff j) ∈ crSubring p ι) :
    BTrivial (BC p) (fun g => X.rhoAdic p (resK K ι g)) := by
  have ht : Jet.tate ((a.sys pp K).pp p ι) =
      pEmbed p ι (- BD.t (tateCycloCp p ι)) := a.frame.anchor_tHere pp p ι
  have hm (i) : glEntries (X.pp p ι) i ∈ crSubring p ι := by
    have hi := h.pp (compared_sum hx a).period p ι i
    rw [ht] at hi
    have hne : pEmbed p ι (- BD.t (tateCycloCp p ι)) ≠ 0 := by simp [BD.t_ne]
    rw [← inv_mul_cancel_left₀ (pow_ne_zero N hne) (glEntries _ _), hi, ← inv_pow]
    refine mul_mem (pow_mem ?_ _) (MvPolynomial.eval₂_mem (hc _) (fun _ => ha ..))
    rw [← map_inv₀, crSubring_iff, inv_neg]
    exact neg_mem (BC.t_inv_mem _)
  have hcr : X.Crystalline p ι :=
    ⟨fun i j => hm (true,i,j),fun i j => hm (false,i,j)⟩
  refine ⟨(X.ppD p ι)⁻¹, ?_, fun g => ?_⟩
  · rw [GLIn, inv_inv]
    exact hd.crystalline_iff.mp hcr
  · rw [map_inv]
    change _ * (GeneralLinearGroup.map (BD.act g.val).toRingHom _)⁻¹ = _
    rw [hd.equivariant, _root_.mul_inv_rev, mul_inv_cancel_left]

lemma can_coeff [UnramAlgorithm] : Can (
    ALL (I : Type) [ERep I], listAll I ⟶ₑ INPUT f : I → qbar,
    FIND b : ℕ, ∀ p : Nat.Primes, b < p.val →
      ∀ ι i, (f i : ℂ) ∈ crSubring p ι) := by
  eff_intro I _ e f
  eff_obtain l hl := e
  eff_obtain b hb := UnramAlgorithm.coefficients (l.map f)
  · eff
  eff_use b
  · eff
  intro p hp ι i
  refine (crSubring_mem ..).mpr
    ⟨⟨_,BC.mem_unram (hb _ hp ι _ (List.mem_map.mpr ⟨_,hl i,rfl⟩)).2⟩,?_⟩
  rw [crEmbed_apply]
  exact pEmbedAlg_ι p ι (f i)

public theorem periodAlgorithm_holds [EtCellPBC.{0}] [SmoothGeneric] [ArtinKit]
    [Geo.DRComparison] [Toolkit] [RegularMu] [RatGenMHS] [UnramAlgorithm]
    [CellAPI] [GeomAPI] [SchAPI] [BasicFacts.{0}]
    (pp : PP) [pp.Basic] [Rich pp] (hc : pp.Crystalline)
    (hd : AllSys (Geometric pp) (fun _ _ _ _ _ X => X.IsDeRham)) :
    periodAlgorithm (Geometric pp) := by
  apply sysReduction
  eff_intro' K n X hx
  eff_obtain e he := (can_extractor pp) K n X hx
  · eff
  · eff
  · eff
  eff_obtain s hs := can_model _ e.anchor.terms
  · eff
  eff_obtain d h := (Jet.can_express pp) K n X hx
  · eff
  · eff
  · eff
  eff_obtain t ht := can_model _ d.1.terms
  · eff
  eff_obtain u hu := can_coeff (Σ i, (d.2.2 i).support)
    (fun x => (d.2.2 x.1).coeff x.2)
  · eff
  · eff
  eff_use max s.factorial (max t.factorial u)
  · eff
  constructor
  · intro p hp ι
    obtain ⟨hp,hp'⟩ := max_lt_iff.mp (max_lt_iff.mp hp).2
    exact crystalline hx (hd X hx) h (anchor_cr hc ht hp ι)
      (fun i j hj => hu p hp' ι ⟨i,j,hj⟩)
  · intro p ℓ hne hl
    exact unram he hs hne (max_lt_iff.mp hl).1

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus
