module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxVault
public import OAI.NumberTheory.Langlands.LatticeModifications.Wings
import OAI.NumberTheory.Langlands.LatticeModifications.SimplexBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ExchangeStation
import OAI.NumberTheory.Langlands.LatticeModifications.Strict

/-!
# Perturbing the depth of the seed

Ask `Brisk` at a factor `θ > 1` greater depth. The same secant
request with prices slightly readjusted buys exactly the desired
simplex estimate. This absorbs the fixed cost of switching string
projections, and base depths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Station

open CategoryTheory.Langlands

open Filter _root_.Topology FieldSetup FieldSetup.Scope MGL
set_option autoImplicit false

private lemma shrink {ι : Type*} [Fintype ι] (v : ι → ℝ) {a R : ℝ} (ha : 0 < a) (hr : 0 < R) :
    simplexVol v (a/R) = simplexVol (R • v) a := by
  rw [simplexVol_of_pos v (div_pos ha hr), simplexVol_of_pos _ ha]
  simp only [div_pow, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}
  {r : Station I l y} {A : Badges} {i : I}
  {n k : ℕ} {b : Badge}
  {a h H ε B : ℝ}

variable [GenericKit.{0}] {K : LabelKit} {M : RateAtlas K}


private lemma ink_spool
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox M p C} {Q : Gears} {P : Reserve}
    {R T u : ℝ} (hR : 0 < R) (hT : 0 < T) (ha : 0 < a)
    {s} (hs : (r.s i).side b.col = s)
    {Z : SeedPatch ((r.v i).quake k) s}
    (ink : D.Inked Q (r.x b) (r.micro i b) (P.bits b) (fun (_ : Unit) => Z)
      ((r.s i).color b.col) ((r.s i).score b) (u*T) (r.walk b)
      (a/R) (h/T) (H/T) ε B) :
    ∃ array,
      (∀ x ∈ array, x ∈ Z.room (u*T) (r.walk b)) ∧
      r.InkInput D Q P b i array (u*h) (u*H) (B * Z.area)
        ((1-ε) * (u*(H-h)) * (Z.area * simplexVol (R • r.walk b) a)) := by
  subst s
  obtain ⟨array,hx,hcard,hgap⟩ := ink
  refine ⟨array,fun x h => (hx x h).choose_spec,?_,?_⟩
  · simpa [mul_assoc] using hcard
  · have e (z) : u*T*(z/T) = u*z := by field_simp
    dsimp only at hgap
    rw [shrink _ ha hR, ← sub_div,e,e,e, Finset.sum_const, Finset.card_univ,
      Fintype.card_unit, one_smul] at hgap
    exact le_trans (by apply le_of_eq; ring) hgap

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {D : ∀ i, Vox M p (C i)} {f : Fleet M p}

def Coil (r : Station I l y) (D : ∀ i, Vox M p (C i))
    (Q : Gears) (P : Reserve) (b : Badge) (v : Viewport U)
    (a h H ε R : ℝ) (X : Plinth r.v k) :=
  ∃ m, ∃ N ≥ 0, ∀ᶠ i in U.f,
    ∃ array : Finset ((r.v i).quake k).Pair,
      (∀ x ∈ array, x.Tier m ∧ x ∈ X.zone i (v.width i • R • r.walk b)) ∧
      r.InkInput (D i) Q P b i array (v.width i*h) (v.width i*H) N
        ((1-ε) * (v.width i*(H-h)) * (X.area * simplexVol (R • r.walk b) a))

lemma Valid.pinwheel {hood Ω} (hv : r.Valid U A) (hb : b ∈ A.atSlot k)
    (hB : ‖r.s0.color b.col‖ < B) (hD : ∀ i, f.has (D i))
    (ff : Footfall S n hood Ω)
    (br : f.BriskOn l (y k) n B hood)
    {P : Reserve} (hp : ∃ j, P b j = true)
    {v : Viewport U} (hw : ∃ d > 0, ∀ᶠ i in U.f, d ≤ v.width i)
    (ha : 0 < a) (hh : a < h) (hH : h < H) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ R in atTop, ∀ X : Plinth r.v k,
      (y k).Accepts X.reading (r.s0.side b.col) → X.Faint U n Ω →
      ‖X.base‖ ≤ δ * R →
      r.Coil D (f.gears S.chassis) P b v a h H ε R X := by
  let s := r.s0.side b.col
  have hb' := (Badges.mem_atSlot.mp hb)
  have hk : k ∈ A.slots := Finset.mem_image.mpr ⟨b,hb'⟩
  have ord : Ordered p (y k) s (r.s0.color b.col) := hb'.2 ▸ hv.strict b hb'.1
  obtain ⟨Z,hZ,hcompact,hZ'⟩ : ∃ Z ∈ 𝓝 (r.s0.color b.col), IsCompact Z ∧
      ∀ t ∈ Z, Ordered p (y k) s t ∧ ‖t‖ ≤ B := by
    have : {t | Ordered p (y k) s t} ∩ {t | ‖t‖ ≤ B} ∈ 𝓝 _ :=
      inter_mem ((ordered_open ..).mem_nhds ord)
        ((continuous_norm.tendsto _).eventually (ge_mem_nhds hB))
    obtain ⟨Z,hzc,hz,h⟩ := exists_compact_subset isOpen_interior
      (mem_interior_iff_mem_nhds.mpr this)
    exact ⟨Z,mem_interior_iff_mem_nhds.mp hz,hzc,fun _ ht => by
      have ha := interior_subset (h ht); exact ha⟩
  obtain ⟨j,hj⟩ := hp
  let c := (r.v0.quake k).toll + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos (Quake.toll_nonneg _) one_pos
  obtain ⟨l₀,hl,U₀,hU,-,pay⟩ := br s (r.x b) j hcompact hZ' c hc (r.walk b)
    (hv.native_speed hb).spreadAxes
  obtain ⟨θ,hθ,hθ'⟩ := exists_between (show 1 < h/a by simpa [one_lt_div ha] using hh)
  have ht : 0 < θ := zero_lt_one.trans hθ
  obtain ⟨δ,hδ,vault⟩ := hv.vault hb ff hw hθ
  obtain ⟨d,hd,hw⟩ := hw
  refine ⟨δ,hδ,?_⟩
  have htop : Tendsto (fun R => θ*R) atTop atTop := tendsto_id.const_mul_atTop ht
  filter_upwards [vault,eventually_gt_atTop 0,
    ((tendsto_const_nhds (x := H)).div_atTop htop).eventually (gt_mem_nhds hl),
    (htop.const_mul_atTop hd).eventually (eventually_gt_atTop U₀)]
    with R vault hr hsmall htop X hacc hX hbase
  obtain ⟨m,vault⟩ := vault X hacc hX hbase
  let T := θ*R
  have hT : 0 < T := mul_pos ht hr
  have hh' : a/R < h/T := by
    rw [show h/T = h/θ/R by unfold T; field_simp]
    apply (div_lt_div_iff_of_pos_right hr).mpr
    rw [lt_div_iff₀ ht, mul_comm]; exact (lt_div_iff₀ ha).mp hθ'
  obtain ⟨N,hN,pay⟩ := pay (div_pos ha hr) hh'
    ((div_lt_div_iff_of_pos_right hT).mpr hH) hsmall he
  obtain ⟨score,hscore⟩ := (hv.s.score _ hb'.1).abs.isBoundedUnder_le
  have gm : Tendsto (fun i => r.micro i b) U.f (comap Micro.M atTop) :=
    tendsto_comap_iff.mpr (hv.flight.big _ hb'.1)
  refine ⟨m,N * X.area, mul_nonneg hN.le X.area_nonneg,?_⟩
  filter_upwards [vault,gm.eventually (pay m X.mask score),
    hv.toll hk,(hv.s.color _ hb'.1).eventually hZ, hw,hscore,hv.s.side _ hb'.1]
    with i vault pay htoll hz hw hscore hs
  have htoll' : ((r.v i).quake k).Toll c := by
    refine ⟨hc.le,?_⟩
    rcases htoll.2 with h|⟨i,j,hij,t,h,h'⟩
    · exact .inl h
    · exact .inr ⟨i,j,hij,t,h,h'.trans (lt_add_one _).le⟩
  obtain ⟨Z,hmask,snug,vault⟩ := vault
  have ink := pay (D i) (hD i) _ rfl htoll' Z hmask snug _ hz _
    (lt_of_lt_of_le htop (mul_le_mul_of_nonneg_right hw hT.le)) (P.bits b) rfl hj _ hscore
  obtain ⟨array,harray,hin⟩ := ink_spool hr hT ha hs ink
  have e : Z.area = X.area := by unfold SeedPatch.area Plinth.area; rw [hmask]
  rw [e] at hin
  exact ⟨array, fun x hx => vault x (harray x hx), hin⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Station
