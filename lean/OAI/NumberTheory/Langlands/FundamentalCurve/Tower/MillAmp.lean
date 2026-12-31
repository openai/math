module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.LambdaRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.ProfileRules
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Stability
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! Amplifying the whole mill; clear identifications; laws for denominators. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill

open CategoryTheory.Langlands

open Level
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {q : LieQuotient T.K}
    (m : Mill q)

@[implicit_reducible] def amp (W : B.R.NG) : Mill q :=
  { m with V := m.V ⊗ₒ W }

/-- Structural isomorphism of the amplified wire. -/
abbrev assoc (W : B.R.NG) : IsoA (m.wire ⊗ₒ W) (m.amp W).wire :=
  tAssoc ..

theorem amp_kernel (W : B.R.NG) (A : Profile q.G) :
    (m.amp W).kernel A =
      (B.R.ng.map (m.assoc W).hom).push ((m.kernel A).tensor ⊤) := by
  change _ = (tAssoc ..).hom.push _
  unfold kernel
  erw [Sb.assoc_push_tensor, Sb.top_tensor_top]
  rfl

variable [SecondCountableTopology T.K]
    {m} {L : T.Level} [L.wires.Laws] {A C : Profile q.G}
    {X Y X' Y' : B.R.NG} {i : Mor X m.wire} {p : Mor m.wire Y} {W : B.R.NG}

theorem Into.amp (h : m.Into L C i) (pos : 0 < L.wires.size W) :
    (m.amp W).Into L C (i ▷ₐ W ≫ₐ (m.assoc W).hom) where
  fits := h.fits
  firm := (h.firm.whisker W pos).post (L.wires.clear_tAssoc ..)
  image := by
    rw [AF.map_seq, Mor.range_seq, m.amp_kernel, ← h.image]
    congr 1
    erw [Sb.tensor_top]
    exact ((tRight_exact _).sub_range _).symm

theorem Onto.amp (h : m.Onto L A p) (pos : 0 < L.wires.size W) :
    (m.amp W).Onto L A ((m.assoc W).inv ≫ₐ p ▷ₐ W) where
  fits := h.fits
  firm := (h.firm.whisker W pos).pre (e := (m.assoc W).symm)
    (L.wires.clear_inv (L.wires.clear_tAssoc ..))
  ker := by
    rw [AF.map_seq, Mor.ker_seq, m.amp_kernel, ← h.ker]
    change (tAssoc ..).inv.pull _ = (tAssoc ..).hom.push _
    rw [IsoA.push_eq_pull]
    congr 1
    erw [Sb.tensor_top]
    exact ((tRight_exact _).sub_ker _).symm

theorem Provides.amp (h : m.Provides L A C i p) (pos : 0 < L.wires.size W) :
    (m.amp W).Provides L A C (i ▷ₐ W ≫ₐ (m.assoc W).hom)
      ((m.assoc W).inv ≫ₐ p ▷ₐ W) :=
  ⟨h.below, h.into.amp pos, h.onto.amp pos⟩

theorem Into.iso (h : m.Into L C i)
    {e : IsoA X' X} (he : L.wires.score.Clear e.hom) :
    m.Into L C (e.hom ≫ₐ i) where
  fits := h.fits
  firm := h.firm.pre he
  image := by
    rw [AF.map_seq]
    exact ((B.R.ng.iso e).hom_epic.range_seq _).trans h.image

theorem Onto.iso (h : m.Onto L A p)
    {e : IsoA Y Y'} (he : L.wires.score.Clear e.hom) :
    m.Onto L A (p ≫ₐ e.hom) where
  fits := h.fits
  firm := h.firm.post he
  ker := by
    rw [AF.map_seq]
    exact ((B.R.ng.iso e).hom_monic.ker_seq _).trans h.ker

theorem Provides.iso (h : m.Provides L A C i p)
    {a : IsoA X' X} {b : IsoA Y Y'}
    (ha : L.wires.score.Clear a.hom) (hb : L.wires.score.Clear b.hom) :
    m.Provides L A C (a.hom ≫ₐ i) (p ≫ₐ b.hom) :=
  ⟨h.below, h.into.iso ha, h.onto.iso hb⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
    {L : T.Level} [L.wires.Laws] {X Y X' Y' : B.R.NG}
    {d : L.Z → L.Z → Mor X Y}

theorem MillShape.amp (h : L.MillShape d) (W) (pos : 0 < L.wires.size W) :
    L.MillShape (fun x y => d x y ▷ₐ W) := by
  obtain ⟨_, m, A, C, hw, i, p, h, rfl⟩ := h
  refine ⟨_, m.amp W, A, C, hw, _, _, h.amp pos, ?_⟩
  funext x y
  have e : L.wires.score.Clear (m.assoc W).hom := L.wires.clear_tAssoc ..
  have he : L.wires.score.Clear (m.assoc W).symm.hom := L.wires.clear_inv e
  have a := h.into.firm.strict.rat
  have b := h.onto.firm.strict.rat
  unfold compareOp
  erw [(L.wires.post _ e).tr _ ((L.wires.whisker W pos).rat a),
    (L.wires.pre _ he).tr _ ((L.wires.whisker W pos).rat b),
    (L.wires.whisker W pos).tr _ a, (L.wires.whisker W pos).tr _ b,
    Mor.seq_assoc _ (m.assoc W).hom, (m.assoc W).hom_inv_seq, wr_seq]

theorem MillShape.iso (h : L.MillShape d) {a : IsoA X' X} {b : IsoA Y Y'}
    (ha : L.wires.score.Clear a.hom) (hb : L.wires.score.Clear b.hom) :
    L.MillShape (fun x y => a.hom ≫ₐ d x y ≫ₐ b.hom) := by
  obtain ⟨_, m, A, C, hw, i, p, h, rfl⟩ := h
  refine ⟨_, m, A, C, hw, _, _, h.iso ha hb, ?_⟩
  funext x y
  unfold compareOp
  erw [(L.wires.pre _ ha).tr _ h.into.firm.strict.rat,
    (L.wires.post _ hb).tr _ h.onto.firm.strict.rat]
  simp only [Mor.seq_assoc]


/-- Identification data move with the poses. -/
def MillShift (L : T.Level) : Prop :=
  ∀ ⦃q : LieQuotient T.K⦄ ⦃m : Mill q⦄ ⦃A C : Profile q.G⦄ ⦃X Y : B.R.NG⦄
    ⦃i : Mor X m.wire⦄ ⦃p : Mor m.wire Y⦄ (h : m.Provides L A C i p) (x y : L.Z),
      m.Provides L
        (A.right (TimeGroup.map (projOfLE h.below) x))
        (C.right (TimeGroup.map (projOfLE h.below) y))
        (L.wires.score.tr y i)
        (L.wires.score.tr x p)

theorem MillShape.shift (h : L.MillShape d) (H : L.MillShift) (u v) :
    L.MillShape (fun x y => d (u * x) (v * y)) := by
  obtain ⟨_, m, A, C, hw, i, p, h, rfl⟩ := h
  refine ⟨_, m, _, _, ?_, _, _, H h u v, ?_⟩
  · rw [Profile.mass_right, Profile.mass_right, hw]
  funext x y
  exact congrArg₂ (· ≫ₐ ·)
    (L.wires.score.tr_mul v y h.into.firm.strict.rat)
    (L.wires.score.tr_mul u x h.onto.firm.strict.rat)

/-- These laws are by the form of the denominators themselves (and
covariance). No lower/upper test or existence of gates is needed here. -/
theorem laws_of_shift [L.ground.LambdaRules] [Pattern.CylRules L.K]
    (H : L.MillShift) : L.denoms.Laws where
  cutoff h := (L.isDenominator h).profile.cutoff
  pole h := (L.isDenominator h).shield
  factor h := by
    rcases (L.isDenominator h).shape with
      ⟨_, m, _, _, _, i, p, a, e⟩ | ⟨_, m, _, _, _, i, p, a, e⟩
    · exact ⟨_, i, p, a.into.firm.strict, a.onto.firm.strict,
        .inl fun x y => congrFun (congrFun e x) y⟩
    · exact ⟨_, i, p, a.into.firm.strict, a.onto.firm.strict,
        .inr fun x y => congrFun (congrFun e y) x⟩
  shift h u v :=
    let a := L.isDenominator h
    ⟨a.profile.shift u v,
      a.shape.imp (fun m => m.shift H u v) (fun m => m.shift H v u),
      a.shield.shift u v⟩
  flip h :=
    let a := L.isDenominator h
    ⟨a.profile.flip, a.shape.symm, a.shield.flip⟩
  amp h W pos :=
    let a := L.isDenominator h
    ⟨a.profile, a.shape.imp (fun m => m.amp W pos) (fun m => m.amp W pos), a.shield.whisker W pos⟩
  iso h _ _ ha hb :=
    let a := L.isDenominator h
    ⟨a.profile, a.shape.imp (fun m => m.iso ha hb) (fun m => m.iso ha hb), a.shield.iso ha hb⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
