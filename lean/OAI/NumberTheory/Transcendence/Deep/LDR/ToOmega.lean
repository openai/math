module

public import OAI.NumberTheory.Transcendence.Deep.LDR.Omega
public import OAI.NumberTheory.Transcendence.Deep.LDR.U
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Omega
public import OAI.NumberTheory.Transcendence.Deep.Tray.Trunc
public import OAI.NumberTheory.Transcendence.Geo.Log.Ordinary

/-!
# Comparison U → Ω

The map `toΩ` is characterized by evaluation in trays T with
J = 0: evaluating a U cochain in T is the same as evaluating its
`toΩ` image (`eval_toΩ`).

This works for any cancellative pre-log algebra P. Naturality in
P and in base.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.LDR

open CategoryTheory Function
open Tray (basic basicMap)

variable {B C : Type} [CommRing B] [CommRing C]
    {P Q : PA B} {P' : PA C} {L : ℕ} {T S : Tray.{0}}

/-! ## Form evaluation -/


section
variable (b : (basic B).Hom T) (g : P ⟶ src b)

lemma evalIsMap : P.diff.IsMap T.toCDGA
    (T.incl0.comp g.ring) (fun m => T.dlog (g.map m)) where
  mem x := (show T.deg0 from g.ring x).property
  log_mem _ := T.dlog_mem _
  closed _ := T.d_dlog _
  log_mul _ _ := by rw [map_mul, T.dlog_mul]
  α _ := by
    rw [RingHom.comp_apply, ← g.comm]
    exact T.d_α _
  const := by
    rintro _ ⟨x, rfl⟩
    rw [RingHom.comp_apply, g.base]
    exact (b.basicConstants x).property
  logConst := False.elim
  chain h := False.elim h

/-- Evaluate forms using a map of pre-log algebras. -/
def evalForms : P.diff.cdga.Hom T.toCDGA :=
  (evalIsMap b g).lift

lemma evalForms_of (x : P.A) : (evalForms b g).f (P.diff.of x) = T.incl0 (g.ring x) :=
  (evalIsMap b g).lift_of x

lemma evalForms_base (x : P.A) : (evalForms b g).f0 (P.diff.base x) = g.ring x :=
  GA.Piece.ext (evalForms_of b g x)

lemma evalForms_Dlog (m : P.M) :
    (evalForms b g).f (P.diff.Dlog m) = T.dlog (g.map m) :=
  (evalIsMap b g).lift_Dlog m

def evalΩ (L : ℕ) (ha : T.At L) :
    (Ω L B).obj P ⟶ T.cx :=
  (P.diff.cdga.cx.cut L).desc (evalForms b g).cx (fun n x hx => by
    by_cases h : (L : ℤ) ≤ n
    · exact (uBound T ha n (by omega)).elim ..
    · rw [hx h, map_zero])

lemma evalΩ_π (L : ℕ) (ha : T.At L) (n : ℤ) (x : P.Form n) :
    (evalΩ b g L ha).f n (P.π L n x) = (evalForms b g).cx.f n x := rfl

end

section
variable {b : (basic B).Hom T} {c : (basic C).Hom S}

lemma evalForms_square {f : PLRing.Hom P.toPLRing P'.toPLRing}
    (k : P.diff.Allows P'.diff f.log) (φ : T.Hom S)
    (g : P ⟶ src b) (g' : P' ⟶ src c)
    (h : φ.src.comp g.toHom = g'.toHom.comp f) :
    φ.toCDGA.comp (evalForms b g) = (evalForms c g').comp k.map := by
  apply Diff.hom_ext
  · intro x
    change φ.f ((evalForms b g).f _) = (evalForms c g').f (k.map.f _)
    rw [evalForms_of, k.map_of, evalForms_of]
    exact congrArg S.incl0 (PLRing.Hom.congr_ring h x)
  · intro m
    change φ.f ((evalForms b g).f _) = (evalForms c g').f (k.map.f _)
    rw [evalForms_Dlog, k.map_Dlog, evalForms_Dlog, φ.map_dlog]
    exact congrArg S.dlog (PLRing.Hom.congr_map h m)

lemma evalΩ_over (i : B →+* C)
    (f : P ⟶ (PA.res i).obj P') (φ : T.Hom S)
    (g : P ⟶ src b) (g' : P' ⟶ src c)
    (h : φ.src.comp g.toHom = g'.toHom.comp f.toHom)
    (L : ℕ) (ha : T.At L) (ha' : S.At L) :
    evalΩ b g L ha ≫ φ.cx = ΩOver L i f ≫ evalΩ c g' L ha' := by
  refine Cx.Hom.ext fun n x => ?_
  obtain ⟨y, rfl⟩ := P.π_surjective L n x
  rw [Cx.comp_f, AddMonoidHom.comp_apply, evalΩ_π,
    Cx.comp_f, AddMonoidHom.comp_apply, ΩOver_π, evalΩ_π]
  exact congrArg (fun ψ => ψ.cx.f n y)
    (evalForms_square (PA.allowsOver i f) φ g g' h)

lemma evalΩ_natural {c : (basic B).Hom S} (f : P ⟶ Q) (φ : T.Hom S)
    (g : P ⟶ src b) (g' : Q ⟶ src c)
    (h : φ.src.comp g.toHom = g'.toHom.comp f.toHom)
    (L : ℕ) (ha : T.At L) (ha' : S.At L) :
    evalΩ b g L ha ≫ φ.cx = (Ω L B).map f ≫ evalΩ c g' L ha' :=
  evalΩ_over (RingHom.id B) (P' := Q) f φ g g' h L ha ha'

lemma evalΩ_post {c : (basic B).Hom S} (φ : T.Hom S)
    (g : P ⟶ src b) (g' : P ⟶ src c)
    (h : φ.src.comp g.toHom = g'.toHom)
    (L : ℕ) (ha : T.At L) (ha' : S.At L) :
    evalΩ b g L ha ≫ φ.cx = evalΩ c g' L ha' := by
  rw [evalΩ_natural (𝟙 P) φ g g' h L ha ha', (Ω L B).map_id, Category.id_comp]

end

/-! ## De Rham tray

Equip de Rham itself with a tray structure (when P.M cancellative).
-/

namespace PA

namespace Full
variable (P)

@[implicit_reducible] def pd : P.diff.cdga.PDOver (PDBase.basic B) where
  graded := P.diff.cdga_graded
  nonneg := P.diff.cdga_nonneg
  anchor := P.diff.base.toRingHom.comp P.base
  horiz x := (P.diff.d_of _).trans ((P.diff.Dx_eq_zero _).mpr (P.dx_base x))

abbrev frame : Tray.Frame := (pd P).frame

abbrev log : Prelog P.diff.cdga.deg0 :=
  (P.log.push P.diff.base.toRingHom).assoc

lemma isLog : (log P).IsLog := Prelog.assoc_isLog _

def η : P.log.Hom (log P) P.diff.base.toRingHom :=
  ((P.log.push P.diff.base.toRingHom).toAssoc.comp (P.log.pushHom _))

lemma strict : (η P).IsStrict :=
  (Prelog.toAssoc_strict _).comp (P.log.pushHom_strict _)

lemma exists_dlog :
    ∃ l : (log P).M → P.diff.cdga,
      Diff.LogPart _ (RingHom.id _) (fun a : P.diff.cdga.deg0 => P.diff.cdga.d a) l ∧
      ∀ m, l ((η P).map m) = P.diff.Dlog m := by
  have h : (Diff.abs (log P)).IsOrd (RingHom.id _)
      (fun a : P.diff.cdga.deg0 => P.diff.cdga.d a) :=
    { add := by simp
      mul := P.diff.cdga.d_mul_deg0
      const := False.elim
      chain := False.elim }
  exact h.exists_logPart (strict P)
    ⟨P.diff.Dlog_mul, fun m => (P.diff.d_of _).trans (P.diff.Dx_α m)⟩

def dlog := (exists_dlog P).choose

lemma part :
    Diff.LogPart _ (RingHom.id _) (fun a : P.diff.cdga.deg0 => P.diff.cdga.d a) (dlog P) :=
  (exists_dlog P).choose_spec.1

lemma dlog_η (m) : dlog P ((η P).map m) = P.diff.Dlog m :=
  (exists_dlog P).choose_spec.2 m

lemma dlog_unit (u) : dlog P ((isLog P).unit u) = P.diff.cdga.dlogUnit u := by
  apply P.diff.cdga.eq_dlogUnit
  simpa using ((part P).α ((isLog P).unit u)).symm

variable (hp : IsCancelMul P.M)
include hp

@[implicit_reducible] def tray : Tray where
  toFrame := frame P
  unitOK := (pd P).unitOK
  log := log P
  isLog := isLog P
  cancel := by
    have : IsCancelMul (P.log.push P.diff.base.toRingHom).M := hp
    exact inferInstanceAs (IsCancelMul (P.log.push P.diff.base.toRingHom).assoc.M)
  dlog := dlog P
  dlog_mem n := by
    obtain ⟨m, u, rfl⟩ := (strict P).surj (isLog P) n
    rw [(part P).mul, dlog_η, dlog_unit]
    exact add_mem (P.diff.Dlog_mem m) (P.diff.cdga.dlogUnit_mem _)
  d_dlog n := by
    change P.diff.cdga.d _ = _
    obtain ⟨m, u, rfl⟩ := (strict P).surj (isLog P) n
    rw [(part P).mul, dlog_η, dlog_unit, map_add, P.diff.d_Dlog,
      P.diff.cdga.d_dlogUnit, add_zero]
  dlog_mul := (part P).mul
  d_α := (part P).α

def anchor : (basic B).Hom (tray P hp) :=
  Tray.basicLift (pd P).anchor (pd P).horiz

def ι : P ⟶ src (anchor P hp) :=
  ⟨(η P).bundle, rfl⟩

lemma F (i) : (tray P hp).F i =
    P.diff.cdga.stupidIdeal P.diff.cdga_graded P.diff.cdga_nonneg i :=
  (pd P).fine_F rfl i

lemma piece_zero (L : ℕ) {i : ℤ} (hi : i < L)
    (x : P.Form i) (hx : x.val ∈ (tray P hp).F L) : x = 0 := by
  obtain ⟨y, rfl⟩ := ((pd P).piece_lt hi x).mp hx
  rw [show (pd P).π = 0 from map_zero (pd P).anchor, zero_smul]

lemma J : (tray P hp).J = ⊥ :=
  le_bot_iff.mp fun _ hx => Ideal.mem_bot.mpr (piece_zero P hp 1 (by decide) _ hx)

variable {P}

def lift (b : (basic B).Hom T) (g : P ⟶ src b) :
    (tray P hp).Hom T where
  toCDGA := evalForms b g
  map_F {i} _ hx := by
    rw [F] at hx
    exact P.diff.cdga.stupid_induction hx
      (fun _ hi _ h => T.deg_F_of_le hi ((evalForms b g).map_mem h))
      (by intros; rw [map_add]; exact add_mem ‹_› ‹_›)
  map_dpow n a ha := by
    rw [J, Ideal.mem_bot] at ha
    subst a
    cases n <;> simp [DividedPowers.dpow_eval_zero, DividedPowers.dpow_zero]
  log := (strict P).desc T.isLog _ (g.log.ofEq (RingHom.ext (fun x => (evalForms_base b g x).symm)))
  map_dlog n := by
    obtain ⟨m, u, rfl⟩ := (strict P).surj (isLog P) n
    rw [map_mul, Prelog.Hom.map_unit _ _ T.isLog, T.dlog_mul,
      T.dlog_unit, (strict P).desc_apply]
    change (evalForms b g).f (dlog P _) = _
    rw [(part P).mul, dlog_η, dlog_unit, map_add, evalForms_Dlog, CDGA.Hom.map_dlogUnit]
    rfl

lemma lift_ι (b : (basic B).Hom T) (g : P ⟶ src b) :
    (lift hp b g).src.comp (ι P hp).toHom = g.toHom :=
  PLRing.Hom.ext (RingHom.ext (evalForms_base b g)) (MonoidHom.ext
    (fun m => by exact (strict P).desc_apply ..))

lemma lift_anchor (b : (basic B).Hom T) (g : P ⟶ src b) :
    (lift hp b g).comp (anchor P hp) = b :=
  Tray.basic_ext fun x => congrArg GA.Piece.val
    ((evalForms_base b g (P.base x)).trans (g.base x))

lemma apply_dlog (φ : (tray P hp).Hom T) (m : P.M) :
    φ.f (P.diff.Dlog m) = T.dlog ((φ.src.comp (ι P hp).toHom).map m) := by
  rw [← dlog_η]
  exact φ.map_dlog ((η P).map m)

lemma ext {φ ψ : (tray P hp).Hom T}
    (e : φ.src.comp (ι P hp).toHom = ψ.src.comp (ι P hp).toHom) :
    φ = ψ := by
  have k : φ.toCDGA = ψ.toCDGA :=
    Diff.hom_ext P.diff
      (fun x => congrArg GA.Piece.val (PLRing.Hom.congr_ring e x))
      (fun m => by rw [apply_dlog, apply_dlog, e])
  have h : φ.toFrame = ψ.toFrame := Tray.Frame.Hom.toCDGA_injective k
  obtain ⟨_, φ, _⟩ := φ
  obtain ⟨_, ψ, _⟩ := ψ
  cases h
  cases show φ = ψ from (strict P).ext T.isLog (PLRing.Hom.congr_map e)
  rfl

end Full

/-- Standard model of Ω. -/
structure Standard (P : PA B) (L : ℕ) where
  T : Tray.{0}
  b : (basic B).Hom T
  g : P ⟶ src b
  level : T.At L
  dry : T.J = ⊥
  lift {S : Tray.{0}} (ha : S.At L) (c : (basic B).Hom S) (f : P ⟶ src c) :
    ∃ φ : T.Hom S, φ.comp b = c ∧ φ.src.comp g.toHom = f.toHom
  ext {S : Tray.{0}} {φ ψ : T.Hom S} :
    φ.src.comp g.toHom = ψ.src.comp g.toHom → φ = ψ
  pure {i : ℕ} {j : ℤ} : j < i → ∀ (x : T.Piece j), x.val ∈ T.F i → x = 0
  bijective (n) : Bijective ((evalΩ b g L level).f n)

namespace Full
variable (hp : IsCancelMul P.M) (L : ℕ)

abbrev trunc := (tray P hp).trunc L
abbrev p := (tray P hp).toTrunc L
abbrev c := (p hp L).comp (anchor P hp)
abbrev g : P ⟶ src (c hp L) := ι P hp ≫ srcMap (p hp L) rfl
lemma level : (trunc hp L).At L := (tray P hp).trunc_level _
lemma truncated : (p hp L).IsTrunc L := (tray P hp).toTrunc_isTrunc _

lemma eval : evalForms (c hp L) (g hp L) = (p hp L).toCDGA :=
  Diff.hom_ext P.diff (evalForms_of _ _)
    (fun m => (evalForms_Dlog _ _ m).trans (apply_dlog hp _ m).symm)

lemma bij (n) : Bijective ((evalΩ (c hp L) (g hp L) L (level hp L)).f n) := by
  by_cases hn : n < L
  · rw [← Function.Bijective.of_comp_iff _ (P.π_bijective hn)]
    simp only [Function.comp_def, evalΩ_π, eval]
    change Bijective ((p hp L).cx.f n)
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have h := (truncated hp L).eq_zero.mp (congrArg GA.Piece.val hx)
      rw [Tray.Frame.EF_coe] at h
      exact piece_zero P hp L hn x h
    · intro y
      obtain ⟨x, hx, e⟩ := (truncated hp L).lifts y.property
      exact ⟨⟨x, hx⟩, GA.Piece.ext e⟩
  · exact Cx.bijective_of_subsingletons _ (Ω_isLE _ _ n (by omega))
      (uBound _ (level hp L) n (by omega))

def standard : Standard P L where
  T := trunc hp L
  b := c hp L
  g := g hp L
  level := level hp L
  dry := by
    refine le_bot_iff.mp fun _ hy => Ideal.mem_bot.mpr ?_
    obtain ⟨x, hx, rfl⟩ := (truncated hp L).lifts_J hy
    rw [J, Ideal.mem_bot] at hx
    rw [hx, map_zero]
  lift ha b f := by
    refine ⟨(truncated hp L).lift (lift hp b f) ha, ?_, ?_⟩
    · rw [c, ← Tray.Hom.comp_assoc, (truncated hp L).lift_comp, lift_anchor]
    · rw [g, comp_toHom, srcMap_toHom, ← PLRing.Hom.comp_assoc, ← Tray.Hom.comp_src,
        (truncated hp L).lift_comp, lift_ι]
  ext e := (truncated hp L).cancel.mp (ext hp e)
  pure {i j} hj y hy := by
    obtain ⟨x, hxf, hxd, e⟩ := (truncated hp L).lifts_F_deg hy y.property
    have hx : x = 0 :=
      congrArg GA.Piece.val (piece_zero P hp i hj ⟨x, hxd⟩ hxf)
    exact GA.Piece.ext (e.symm.trans (by rw [hx, map_zero]; rfl))
  bijective := bij hp L

end Full

lemma exists_standard (P : PA B) (L) (hp : IsCancelMul P.M) :
    Nonempty (Standard P L) :=
  ⟨Full.standard hp L⟩

/-- A chosen standard model. -/
def std (P : PA B) (L) (hp : IsCancelMul P.M) : Standard P L :=
  Classical.choice (P.exists_standard L hp)

end PA

/-! ## Direct U evaluation for dry targets -/

abbrev srcUnder (b : (basic B).Hom T) (g : P ⟶ src b) :=
  PA.under b (g ≫ red b)

def direct (L : ℕ) (b : (basic B).Hom T) (g : P ⟶ src b)
    (ha : T.At L) (hd : T.J = ⊥) : (P.u L).Hom T :=
  Tray.U.directEval (srcUnder b g) ha hd

lemma direct_base (L : ℕ) (b : (basic B).Hom T) (g : P ⟶ src b)
    (ha : T.At L) (hd : T.J = ⊥) :
    (direct L b g ha hd).comp (P.uBase L) = b :=
  Tray.U.directEval_base ..

lemma direct_residue (L : ℕ) (b : (basic B).Hom T) (g : P ⟶ src b)
    (ha : T.At L) (hd : T.J = ⊥) :
    P.uResidue L ≫ residueMap _ (direct_base L b g ha hd) = g ≫ red b := by
  apply PA.hom_ext
  change (direct L b g ha hd).res.comp ((Tray.U.residue _ _).comp _) = _
  rw [← PLRing.Hom.comp_assoc, direct, Tray.U.directEval_residue]
  exact PA.under_toAssoc ..

lemma direct_over (i : B →+* C)
    {b : (basic B).Hom T} {c : (basic C).Hom S}
    (f : P ⟶ (PA.res i).obj P')
    (φ : T.Hom S) (hb : φ.comp b = c.comp (basicMap i))
    (g : P ⟶ src b) (g' : P' ⟶ src c)
    (h : φ.src.comp g.toHom = g'.toHom.comp f.toHom)
    (L : ℕ) (ha : T.At L) (hd : T.J = ⊥) (ha' : S.At L) (hd' : S.J = ⊥) :
    φ.comp (direct L b g ha hd) =
      (direct L c g' ha' hd').comp (PA.uOver L i f) := by
  refine Tray.U.directEval_naturality _ _ _ _ φ _ _ _ _ _ _
    (PA.pull_under_over i φ hb f _ _ ?_)
  rw [Category.assoc, red_over, ← Category.assoc,
    show g ≫ srcOver i φ hb = f ≫ (PA.res i).map g' from PA.hom_ext h,
    Category.assoc, (PA.res i).map_comp]

lemma direct_natural {b : (basic B).Hom T} {c : (basic B).Hom S}
    (f : P ⟶ Q) (φ : T.Hom S) (hb : φ.comp b = c)
    (g : P ⟶ src b) (g' : Q ⟶ src c)
    (h : φ.src.comp g.toHom = g'.toHom.comp f.toHom)
    (L : ℕ) (ha : T.At L) (hd : T.J = ⊥) (ha' : S.At L) (hd' : S.J = ⊥) :
    φ.comp (direct L b g ha hd) =
      (direct L c g' ha' hd').comp (f.u L) :=
  direct_over (RingHom.id B) (P' := Q) f φ hb g g' h L ha hd ha' hd'

lemma direct_post {b : (basic B).Hom T} {c : (basic B).Hom S}
    (φ : T.Hom S) (hb : φ.comp b = c)
    (g : P ⟶ src b) (g' : P ⟶ src c)
    (h : φ.src.comp g.toHom = g'.toHom)
    (L : ℕ) (ha : T.At L) (hd : T.J = ⊥) (ha' : S.At L) (hd' : S.J = ⊥) :
    φ.comp (direct L b g ha hd) = direct L c g' ha' hd' := by
  rw [direct_natural (𝟙 P) φ hb g g' h L ha hd ha' hd', PA.u_id, Tray.Hom.comp_id]

namespace PA.Standard

variable (s : P.Standard L)

def directMap : (P.u L).Hom s.T :=
  direct L s.b s.g s.level s.dry

def iso : (Ω L B).obj P ≅ s.T.cx :=
  (evalΩ s.b s.g L s.level).toIso s.bijective

lemma lift_over (i : B →+* C) {c : (basic C).Hom S} (ha : S.At L)
    (f : P ⟶ (PA.res i).obj (src c)) :
    ∃ φ : s.T.Hom S, φ.comp s.b = c.comp (basicMap i) ∧
      φ.src.comp s.g.toHom = f.toHom :=
  s.lift ha _ ⟨f.toHom, f.over⟩

end PA.Standard

/-! ## The comparison -/

/-- Comparison U → Ω on cancellative pre-log algebras. -/
def toΩ (L : ℕ) (P : PA B) (hp : IsCancelMul P.M) :
    (U L B).obj P ⟶ (Ω L B).obj P :=
  (P.std L hp).directMap.cx ≫ (P.std L hp).iso.inv

lemma eval_toΩ_over (i : B →+* C)
    (f : P ⟶ (PA.res i).obj P')
    (c : (basic C).Hom S) (g : P' ⟶ src c)
    (L : ℕ) (hp : IsCancelMul P.M) (ha : S.At L) (hd : S.J = ⊥) :
    toΩ L P hp ≫ ΩOver L i f ≫ evalΩ c g L ha =
      UOver L i f ≫ (direct L c g ha hd).cx := by
  let s := P.std L hp
  obtain ⟨φ, hb, e⟩ := s.lift_over i ha (f ≫ (PA.res i).map g)
  rw [← evalΩ_over i f φ s.g g e L s.level ha]
  change (s.directMap.cx ≫ s.iso.inv) ≫ s.iso.hom ≫ φ.cx = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (fun ψ => ψ.cx) (direct_over i f φ hb s.g g e L s.level s.dry ha hd)

lemma eval_toΩ (L : ℕ) (hp : IsCancelMul P.M)
    (b : (basic B).Hom T) (g : P ⟶ src b) (ha : T.At L) (hd : T.J = ⊥) :
    toΩ L P hp ≫ evalΩ b g L ha = (direct L b g ha hd).cx := by
  have h := eval_toΩ_over (RingHom.id B) (P' := P) (𝟙 P) b g L hp ha hd
  change toΩ L P hp ≫ (Ω L B).map (𝟙 P) ≫ evalΩ b g L ha =
    (U L B).map (𝟙 P) ≫ (direct L b g ha hd).cx at h
  rwa [(Ω L B).map_id, (U L B).map_id, Category.id_comp, Category.id_comp] at h

lemma toΩ_iso_hom (s : P.Standard L) (hp : IsCancelMul P.M) :
    toΩ L P hp ≫ s.iso.hom = s.directMap.cx :=
  eval_toΩ L hp s.b s.g s.level s.dry

lemma toΩ_over (L : ℕ) (i : B →+* C)
    (hp : IsCancelMul P.M) (hp' : IsCancelMul P'.M) (f : P ⟶ (PA.res i).obj P') :
    UOver L i f ≫ toΩ L P' hp' = toΩ L P hp ≫ ΩOver L i f := by
  let s := P'.std L hp'
  rw [← cancel_mono s.iso.hom, Category.assoc, Category.assoc, toΩ_iso_hom]
  exact (eval_toΩ_over i f s.b s.g L hp s.level s.dry).symm

lemma toΩ_natural (L : ℕ)
    (hp : IsCancelMul P.M) (hq : IsCancelMul Q.M) (f : P ⟶ Q) :
    (U L B).map f ≫ toΩ L Q hq = toΩ L P hp ≫ (Ω L B).map f :=
  toΩ_over L (RingHom.id B) (P' := Q) hp hq f

lemma toΩ_map (L : ℕ) (i : B →+* C)
    (P : PA C) (hp : IsCancelMul P.M) :
    (UMap L i).app P ≫ toΩ L P hp =
      toΩ L ((PA.res i).obj P) hp ≫ (ΩMap L i).app P :=
  toΩ_over L i (P := (PA.res i).obj P) (P' := P) hp hp (𝟙 _)

lemma direct_changeBoundary {a : (basic B).res.Hom P.toPLRing}
    (h : P.HasBase a) (L : ℕ)
    (b : (basic B).Hom T) (g : P ⟶ src b) (ha : T.At L) (hd : T.J = ⊥)
    (e : (g ≫ red b).toHom.comp a = b.res) :
    (direct L b g ha hd).comp (PA.changeBoundary h L) =
      Tray.U.directEval ⟨b, (g ≫ red b).toHom, e⟩ ha hd := by
  apply Tray.U.eq_directEval
  rw [Tray.UBase.map_comp, PA.changeBoundary, Tray.U.map_under, ← Tray.UBase.pull_map,
    direct, Tray.U.directEval_under]
  exact Tray.UBase.ext rfl (PA.under_toAssoc ..)

end OAI.NumberTheory.Transcendence.Deep.LDR
