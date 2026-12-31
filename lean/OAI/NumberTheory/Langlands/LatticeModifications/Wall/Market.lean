module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallReservoir
public import OAI.NumberTheory.Langlands.LatticeModifications.StencilForm.Tangential
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Solid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Box
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portrait

/-!
# Pricing coupons for mosaic centers

Low interface. In a `Brocade`, `Prices c n U X e` means that on rig X the vertical
fee e represents the coupon aimed at the clipped center-depth toll
with clip threshold n times the Ordnance depth, selectivity U (on labels),
and seal c (framing choice; possibly trivial).

Two specifications of desired behavior:

* `Trade` is for existence, uniqueness, positivity and readings at an Ordnance.
* `Prize` is for the energy calculation.

The data in a Brocade is global so that we can relate pricing performed in
different Ordnances.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG

variable {R : Roster} {S : Shape R}

structure Setting.Coin (D : Setting R) (U : Set D.Stone) : Prop where
  clopen : IsClopen U
  fixed : Plaques.Fixed R.JBox U

structure Ordnance.Usable (A : Ordnance S) : Prop where
  solid : A.T.Solid
  exactOnly : A.N = .exactOnly S
  portrait : A.D.Portrait

structure Brocade (S : Shape R) where
  form : StencilForm S.dim ((S.Panel → ℝ) × ℝ)
  aperture : ℝ
  Seal : Setting R → Type
  toll {D : Setting R} (c : Seal D) {F : FieldOver R.toGround} (C : Scene S F)
    (σ : Tag R.p F.K) (h : ∀ j, C.tag j = σ) (U : Set D.Stone) (t : ℝ)
    (x : C.Strings) (l : D.Stone) : ℝ
  Prices {A : Ordnance S} (c : Seal A.D) (n : ℕ+)
    (U : Set A.D.Stone) (X : A.Rig) (e : VDivR X.farm.param) : Prop

/-- Aperture zone financed at principal width. -/
def Shape.Backs (S : Shape R) (κ : ℝ) (x : S.Panel → ℝ) (y : ℝ) : Prop :=
  0 ≤ y ∧ S.ValidWidth (x - (y/κ) • S.principal)

lemma Shape.Backs.fund {O : Layer S} {M : Farm O} {e : VDivR M.param}
    {κ : ℝ} {x : S.Panel → ℝ} {y : ℝ} (hb : S.Backs κ x y)
    (hw : ∀ ⦃w⦄, S.ValidWidth w → M.hrz w ∈ M.special.gd.weak)
    (hk : 0 < κ) (he : M.hrz S.principal - κ • M.cl e ∈ M.special.gd.weak) :
    M.hrz x - y • M.cl e ∈ M.special.gd.weak := by
  have h : (y/κ) • (M.hrz S.principal - κ • M.cl e) ∈ M.special.gd.weak :=
    M.special.gd.weak.smul_mem' ⟨_,div_nonneg hb.1 hk.le⟩ he
  have z := M.special.gd.weak.add_mem (hw hb.2) h
  rwa [map_sub,map_smul,smul_sub,smul_smul,div_mul_cancel₀ _ hk.ne',← add_sub_assoc,
    sub_add_cancel] at z

namespace Brocade

open VDivR

variable (m : Brocade S) (A : Ordnance S) (c : m.Seal A.D) (n : ℕ+)

structure Trade : Prop where
  pos : 0 < m.aperture
  issue {U} : A.D.Coin U → ∃ X : A.Rig, ∃ e, m.Prices c n U X e
  unique {X : A.Rig} {U e f} :
    m.Prices c n U X e → m.Prices c n U X f → e = f
  up {X Y : A.Rig} {U e} (a : X.Arrow Y) :
    m.Prices c n U X e → m.Prices c n U Y (a.transplant.fee e)
  coin {X : A.Rig} {U e} : m.Prices c n U X e → A.D.Coin U
  eff {X : A.Rig} {U e} : m.Prices c n U X e → Eff e
  below {X : A.Rig} {U e} : m.Prices c n U X e → Eff ((n:ℕ) • scalar _ - e)
  empty {X : A.Rig} {e} : m.Prices c n ∅ X e → e = 0
  mono {X : A.Rig} {U V e f} :
    m.Prices c n U X e → m.Prices c n V X f → U ⊆ V → Eff (f - e)
  apart {X : A.Rig} {U V e f} :
    m.Prices c n U X e → m.Prices c n V X f → Disjoint U V →
      Disjoint (X.farm.supp e) (X.farm.supp f)
  union {X : A.Rig} {U V e f} :
    m.Prices c n U X e → m.Prices c n V X f → Disjoint U V →
      m.Prices c n (U ∪ V) X (e + f)
  fund {X : A.Rig} {U e} : m.Prices c n U X e →
    X.farm.hrz S.principal - m.aperture • X.farm.cl e ∈ X.farm.special.gd.weak
  read {X : A.Rig} {U e} {F : FieldOver R.toGround} {C : Scene S F} {t} :
    m.Prices c n U X e → A.Active C t →
      ∀ σ (h : ∀ j, C.tag j = σ) (x : C.Strings) l,
        X.M.read X.r t x l e = m.toll c C σ h U ((n:ℕ)*A.depth) x l

def Prize (ν : A.D.Trace) (X : A.Rig) (C : X.farm.Crop) : Prop :=
  ∀ ⦃U e⦄, m.Prices c n U X e → ∀ (hU : IsClopen U) (ls : List ((S.Panel → ℝ) × ℝ)),
    ∑ i, (C.row i).eval e *
        C.mass (ls.map (fun z => X.farm.hrz z.1 - z.2 • X.farm.cl e)) i =
      (n:ℕ) * ν (LocallyConstant.charFn ℝ hU) * m.form.table ls / S.dim.factorial

structure Ready (r : Reservoir) : Prop where
  pos : 0 < m.aperture
  trade (A : Ordnance S) (c : m.Seal A.D) (n : ℕ+) :
    A.Usable → A.Epoch → m.Trade A c n
  prize {A : Ordnance S} (c : m.Seal A.D) (n : ℕ+)
    {ν : A.D.Trace} {w : A.Epoch} : A.Usable → r.accept ν w →
      ∀ X, m.Prize A c n ν X (w.ledger.crop X)

end Brocade

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Backs

open Filter _root_.Topology

variable {R : Roster} {S : Shape R} {κ y : ℝ} {x : S.Panel → ℝ}

lemma smul (h : S.Backs κ x y) {a : ℝ} (ha : 0 < a) :
    S.Backs κ (a • x) (a * y) := by
  refine ⟨mul_nonneg ha.le h.1,?_⟩
  rw [mul_div_assoc,mul_smul,← smul_sub]
  exact h.2.smul ha

lemma of_le (h : S.Backs κ x y) (hk : 0 < κ) {z} (hz : 0 ≤ z) (hzy : z ≤ y) :
    S.Backs κ x z := by
  rcases hzy.eq_or_lt with rfl|hlt
  · exact h
  have hw := (S.valid_principal.smul
    (div_pos (sub_pos.mpr hlt) hk)).partialWidth.add_full h.2
  refine ⟨hz,?_⟩
  rwa [sub_div,sub_smul,show (y/κ) • S.principal - (z/κ) • S.principal + (x - (y/κ) • S.principal) =
    x - (z/κ) • S.principal from ?_] at hw
  abel

lemma valid (h : S.Backs κ x y) (hk : 0 < κ) : S.ValidWidth x := by
  simpa using (h.of_le hk le_rfl h.1).2

lemma compact (κ : ℝ) {K : Set (S.Panel → ℝ)} (hc : IsCompact K)
    (hw : ∀ x ∈ K, S.ValidWidth x) :
    ∃ d > 0, ∀ x ∈ K, ∀ y ∈ Set.Icc 0 d, S.Backs κ x y := by
  have ev : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ x ∈ K, S.ValidWidth (x - (y/κ) • S.principal) := by

    apply hc.eventually_forall_of_forall_eventually
    intro x hx
    unfold ValidWidth
    rw [eventually_all]
    intro i
    have hh : Continuous (fun z : ℝ × (S.Panel → ℝ) =>
        fun j => (z.2 - (z.1/κ) • S.principal) ⟨i,j⟩) :=
      continuous_pi (fun j => (continuous_apply _).comp
        (continuous_snd.sub ((continuous_fst.div_const κ).smul continuous_const)))
    apply (hh.tendsto (0,x)).eventually
    simpa using (InBand.eventually (hw x hx i))
  obtain ⟨d,hd,f⟩ := Metric.eventually_nhds_iff.mp ev
  exact ⟨d/2, half_pos hd, fun _ hx _ hy => ⟨hy.1, f (by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hy.1]
    exact hy.2.trans_lt (half_lt_self hd)) _ hx⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Backs
