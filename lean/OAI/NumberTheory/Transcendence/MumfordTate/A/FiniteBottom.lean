module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ModTrans
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiScheme
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellAPI
public import OAI.NumberTheory.Transcendence.Eff.ZMod
public import OAI.NumberTheory.Transcendence.Eff.GaloisCylinder
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.PeelCoh
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Coherent
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Computing finite Galois action: bottom degree via algebraic points

If all vertices start at or above degree n, we can test cohomology in
degree n via algebraic points at the bottom. We extract the sufficiency
of testing *algebraic* points from the specification of the Betti
algorithm itself: it distinguishes classes based only on values of
representatives on effectively describable simplices!
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Effective.FiniteGal
open Betti Cell MumfordTate Geo

abbrev S := algebraMap ℚ ℂ
abbrev ptC := Sp.pt S
lemma lands : LandsIn S qbar := .rat
def algPt := Sp.pt lands.lift

lemma sigma_lift (σ : GQ) (a) : σ (lands.lift a) = lands.lift a := by
  simp only [eq_ratCast, map_ratCast]

@[effect] lemma can_algPt [EnumQbar] : Eff algPt.hom := by
  change Eff (Sp.map lands.lift)
  have : lands.lift = algebraMap ℚ qbar := Subsingleton.elim ..
  rw [this]
  eff

@[effect] lemma can_ptC [AnSA] : Can (baseExact ptC) := by
  unfold ptC S
  eff

variable {V : SchFT ℚ}

def conjPt (σ : GQ) (x : V.pt algPt) : V.pt algPt :=
  ⟨x.val.map σ.toRingHom, Sp.ptEquiv.injective (Subsingleton.elim ..)⟩

def asC (x : V.pt algPt) : V.pt ptC :=
  ⟨x.val.map (algebraMap qbar ℂ), Sp.ptEquiv.injective (Subsingleton.elim ..)⟩

@[effect] lemma can_asC [EnumQbar] [AnSA] [SchAPI] [PointAPI] :
    Can (ESCH ℚ V, INPUT x : V.pt algPt, esaC (asC x)) := by
  eff_intro V _ _ x
  eff_change esaC (x.val.map (algebraMap qbar ℂ))
  esa_eff

lemma can_conj [EnumQbar] [SchAPI] [PointAPI] :
    Can (ESCH ℚ V, INPUT x : V.pt algPt, cylinder id fun σ => getE (conjPt σ x)) := by
  eff_intro V _ _ x
  eff_obtain a ha : FIND a, AGFrame.names a x.val
  · eff_search
    · exact AGFrame.exists_name _
    · eff
    · eff
  eff_apply cylinder.map GQ id (fun σ => getE (fun i => σ (a i)))
  · eff_apply cylinder.finite GQ id _ (fun σ i => getE (σ (a i)))
    · eff
    eff_intro i
    eff_apply cylinder.observe GQ id (a i)
    eff
  eff_intro σ _
  eff_apply PointAPI.ofName ℚ qbar V algPt (conjPt σ x) (fun i => σ (a i))
    (AGFrame.names_map ha σ.toRingHom) <;> eff

variable (X : Cell (SchFT ℚ)) (n : ℤ)
    (h : ∀ i, n ≤ X.deg i)

abbrev Test := (i : {i : X.ι // X.deg i + 0 = n}) × (X.X i.val).pt algPt

def conj (σ : GQ) (t : Test X n) : Test X n :=
  ⟨t.1, conjPt σ t.2⟩

include h in
lemma bot (t : Test X n) : X.BotDegree t.1.val := by
  intro j
  have := t.1.property
  exact le_trans (by omega) (h j)

abbrev coeff (m : ℕ) :=
  via (SFT.anFunctor ptC) (ZMod m)

def evalTest (h : ∀ i, n ≤ X.deg i) (t : Test X n) {m : ℕ}
    (x : X.HB ptC (ZMod m) n) : ZMod m :=
  value (asC t.2) (X.botRestr (coeff m) t.1.val (bot X n h t) t.1.property x)

variable {X n} {m : ℕ}

abbrev complexB (X : Cell (SchFT ℚ)) (m) := X.coh (coeff m)

lemma eval_cl (t : Test X n)
    {x : (complexB X m).E n} (hx : (complexB X m).Cycle x) :
    evalTest X n h t ((complexB X m).cl x) =
      (x.val t.1.val 0) (ContinuousMap.const (simplex 0) (asC t.2)) := by
  rw [evalTest, botRestr_cl _ _ _ _ _ hx]
  exact value_cl (asC t.2) (X.bot_cycle _ _ (bot X n h t) t.1.property hx)

lemma eval_modTrans [ArtinKit] [NeZero m] (t : Test X n)
    (σ : GQ) (x : X.HB ptC (ZMod m) n) :
    evalTest X n h (conj X n σ t) (X.modTrans S S σ m n x) =
      evalTest X n h t x := by
  let f := X.botIncl t.1.val (bot X n h t)
  let V := X.X t.1.val
  change
    value (asC (conjPt σ t.2))
      (singleB ptC (ZMod m) 0 V ((single V).shiftB ptC (ZMod m) t.1.property
        (pullB ptC (ZMod m) n f (X.modTrans S S σ m n x)))) =
    value (asC t.2)
      (singleB ptC (ZMod m) 0 V ((single V).shiftB ptC (ZMod m) t.1.property
        (pullB ptC (ZMod m) n f x)))
  rw [← modTrans_pullB lands lands (sigma_lift σ) _ _ f,
    ← modTrans_shiftB _ lands lands (sigma_lift σ)]
  exact value_modTrans lands lands (sigma_lift σ) _ _ t.2 _ _ rfl
    (Scheme.pt.map_map ..) _

variable [AnSA] [EnumQbar] [CellAPI] [PointAPI]

@[effect] lemma can_evalTest :
    Can (ECELL ℚ X, INPUT (n : ℤ) (m : ℕ), ALL h,
      INPUT (t : Test X n) (x : X.HB ptC (ZMod m) n),
        getE (evalTest X n h t x)) := by
  eff_intro' X n m h t
  eff_intro x
  eff_obtain c hc (alg) : FIND c : (complexB X m).E n,
      (complexB X m).Cycle c ∧ (complexB X m).cl c = x
  · eff_change getE x; eff
  rw [← hc.2, eval_cl h _ hc.1]
  eff_apply alg t.1.val 0 _
  · eff
  · eff
  · eff_change esa (fun _ : simplex 0 => asC t.2)
    esa_eff

omit [EnumQbar] [CellAPI] [PointAPI] in
lemma lift_simplex [AGFrame V] (hv : Can (schemeData V))
    (s : C(simplex 0, V.pt ptC)) (hs : Can (esa s)) :
    ∃ y : V.pt algPt, s = ContinuousMap.const _ (asC y) := by
  let t : simplex 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  have : Can (esaC t) := by
    change Can (esaC (fun _ : Fin 1 => (1 : ℝ)))
    esa_eff
  have : SA.Const ∅ (s t) := by esa_sa
  obtain ⟨y,hy⟩ := (SA.pt_const_iff (s t).val).mp this.val
  refine ⟨⟨y, Sp.ptEquiv.injective (Subsingleton.elim ..)⟩, ContinuousMap.ext fun u => ?_⟩
  rw [Subsingleton.elim u t]
  exact Subtype.ext hy.symm

omit [EnumQbar] [CellAPI] [PointAPI] in
lemma eval_ext [CellRep X]
    (hX : Can (cellData X)) (hf : Can (finData (X.HB ptC (ZMod m) n)))
    (x y : X.HB ptC (ZMod m) n)
    (he : ∀ t, evalTest X n h t x = evalTest X n h t y) : x = y := by
  obtain ⟨r,hr⟩ := hf.of_finData x
  refine deterministic (by eff) hr ?_
  obtain ⟨c,⟨hc,rfl⟩,alg⟩ := hr
  obtain ⟨d,hd,rfl⟩ := Cx.cl_surj y
  refine ⟨d,⟨hd,rfl⟩,?_⟩
  intro i ai hi q aq hq
  specialize alg i ai hi q aq hq
  by_cases hdeg : X.deg i + q = n
  · have hq' : q ≤ 0 := by have := h i; omega
    rcases eq_or_lt_of_le hq' with rfl | neg
    · intro s as' hs
      specialize alg s as' hs
      have : Eff i := ⟨_, hi⟩
      obtain ⟨z,rfl⟩ := lift_simplex (V := X.X i) (by eff) s ⟨_, hs⟩
      specialize he ⟨⟨i,hdeg⟩,z⟩
      rw [eval_cl h _ hc, eval_cl h _ hd] at he
      exact (congrArg (fun a => Solves (getE a) _) he).mp alg
    · intro s
      cases q with
      | ofNat k => exact False.elim ((Int.natCast_nonneg k).not_gt neg)
      | negSucc => exact s.elim
  · beta_reduce
    rw [d.supp i q hdeg, ← c.supp i q hdeg]
    exact alg

omit [AnSA] in
lemma can_conjTest :
    Can (ECELL ℚ X, INPUT n, INPUT t : Test X n,
      cylinder id fun σ => getE (conj X n σ t)) := by
  eff_intro' X n t
  eff_apply cylinder.map GQ id (fun σ => getE (conjPt σ t.2))
  · eff_apply can_conj <;> eff
  unfold conj
  eff

abbrev modTask (X : Cell (SchFT ℚ)) [CellRep X] (n : ℤ) (m : ℕ)
    (x : X.HB ptC (ZMod m) n) :=
  cylinder id fun σ => getE (X.modTrans S S σ m n x)

lemma bottom [ArtinKit] :
    Can (ECELL ℚ X, INPUT (n : ℤ) (m : ℕ), ALL [NeZero m] (_ : ∀ i, n ≤ X.deg i),
      finData (X.HB ptC (ZMod m) n) ⟶ₑ INPUT x, modTask X n m x) := by
  eff_intro X _ hX n m _ h hf x
  eff_obtain t ht := can_choose_find {y // x ≠ y} (fun _ => Test X n)
    (fun y t => evalTest X n h t x ≠ evalTest X n h t y.val)
  · eff
  · eff_intro y
    eff_search
    · by_contra! he
      exact y.property (eval_ext h hX.can hf.can _ _ he)
    · eff
    · eff
  eff_apply cylinder.map GQ id (fun σ => getE (fun y => conj X n σ (t y)))
  · eff_apply cylinder.finite GQ id {y // x ≠ y} (fun σ y => getE (conj X n σ (t y)))
    · eff
    eff_intro y
    eff_apply can_conjTest <;> eff
  eff_intro σ _
  eff_search_eq fun z => ∀ y,
    evalTest X n h (conj X n σ (t y)) z = evalTest X n h (t y) x
  · intro z
    constructor
    · intro hz
      obtain ⟨y,rfl⟩ := (X.bijective_modTrans lands lands (sigma_lift σ) m n).surjective z
      have he : x = y := by
        by_contra hxy
        specialize hz ⟨y,hxy⟩
        rw [eval_modTrans] at hz
        exact ht ⟨y,hxy⟩ hz.symm
      rw [he]
    · rintro rfl y
      exact eval_modTrans ..
  · eff
  · eff

end OAI.NumberTheory.Transcendence.Effective.FiniteGal
