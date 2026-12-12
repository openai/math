module

public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Transcendence.Geo.Log.Family
public import OAI.NumberTheory.Transcendence.Deep.Frob.Units

/-!
# Hollow log structure associated to a line bundle

On a scheme X with a line L, use the log structure whose monoid consists
of frames of nonnegative powers of L (with structure value zero in
positive degree). As lines have stalks the ring itself in our conventions,
the log stalks are just ℕ × units.

We establish basic facts and study the resulting log one-forms.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Hollow

open AlgebraicGeometry CategoryTheory Filter Multiplicative
open scoped Topology

section Monoid
variable (R : Type) [CommRing R]

abbrev M := Multiplicative ℕ × Rˣ

abbrev log : Prelog R where
  M := M R
  α := {
    toFun := fun x => 0 ^ toAdd x.1 * x.2
    map_one' := by simp
    map_mul' := by
      intro x y; simp [pow_add]; ring }


variable {R} {S : Type} [CommRing S]

lemma α (x : M R) : (log R).α x = 0 ^ toAdd x.1 * x.2 := rfl

lemma isLog [Nontrivial R] : (log R).IsLog := by
  intro u
  refine ⟨(1,u), by simp, ?_⟩
  rintro ⟨m,v⟩ e
  change (0:R) ^ toAdd m * v = (u:R) at e
  have h : toAdd m = 0 := by
    by_contra h; rw [zero_pow h, zero_mul] at e; exact u.ne_zero e.symm
  rw [h, pow_zero, one_mul] at e
  exact Prod.ext (toAdd.injective h) (Units.ext e)

def map (φ : R →+* S) : (log R).Hom (log S) φ where
  map := MonoidHom.prodMap (MonoidHom.id _) (Units.map φ)
  comm x := by
    rw [α, α, map_mul, map_pow, map_zero]; rfl

def Z : M R := (ofAdd 1,1)

end Monoid

section Scheme
variable {X Y : Scheme.{0}} (L : X.Line)

def unitAt (x : X) : X.Rawˣ →* (X.𝒪 x)ˣ := Units.map (Pi.evalMonoidHom _ x)

def germs : SheetGerms (fun x : X => M (X.𝒪 x)) where
  RegAt x s := ∃ n : ℕ, (∀ᶠ y in 𝓝 x, toAdd (s y).1 = n) ∧
    (L ^ n).RegAt x (fun y => (s y).2)
  congr := by
    rintro x s t ⟨n,hn,hs⟩ h
    exact ⟨n, (hn.and h).mono fun _ hy => hy.2 ▸ hy.1,
      hs.congr (h.mono fun _ hy => by rw [hy])⟩
  eventually := by
    rintro x s ⟨n,hn,hs⟩
    filter_upwards [hn.eventually_nhds, hs.eventually] using fun y h h' => ⟨n,h,h'⟩
  exists_regAt := by
    rintro x ⟨n,u⟩
    obtain ⟨s,hs,e⟩ := (L ^ toAdd n).sheets.exists_regAt u.val
    change (L ^ toAdd n).RegAt _ _ at hs
    have h : IsUnit (s x) := e ▸ u.isUnit
    exact ⟨fun y => (n,unitAt y (LineBundle.unitize s)),
      ⟨_,Eventually.of_forall (fun _ => rfl),hs.unitize h⟩,
      Prod.ext rfl (Units.ext ((LineBundle.unitize_apply h).trans e))⟩
  local_eq := by
    rintro x s t ⟨n,hn,hs⟩ ⟨m,hm,ht⟩ e
    obtain rfl : n = m := by rw [← hn.self_of_nhds, ← hm.self_of_nhds, e]
    filter_upwards [hn,hm, Sheets.RegAt.eventuallyEq hs ht (by rw [e])] with y h h' h''
    exact Prod.ext (toAdd.injective (h.trans h'.symm)) (Units.ext h'')

abbrev prelog : PrelogSh X.𝒪 where
  stalk x := log (X.𝒪 x)
  sheets := (germs L).sheets
  hasMul := by
    refine ⟨Sheets.global_of_regAt ?_, Sheets.map₂_of_regAt ?_⟩
    · intro x; rw [SheetGerms.regAt_sheets]
      refine ⟨0, Eventually.of_forall (fun _ => rfl), ?_⟩
      rw [pow_zero]
      exact LineBundle.regAt_one _ _
    intro x s t
    rw [SheetGerms.regAt_sheets, SheetGerms.regAt_sheets, SheetGerms.regAt_sheets]
    rintro ⟨n,hn,hs⟩ ⟨m,hm,ht⟩
    refine ⟨n+m, (hn.and hm).mono (fun _ hy => congrArg₂ _ hy.1 hy.2), ?_⟩
    rw [pow_add]
    exact hs.mul ht
  good := Sheets.map_of_regAt (by
    intro x s
    rw [SheetGerms.regAt_sheets]
    rintro ⟨n,hn,hs⟩
    by_cases h : n = 0
    · subst n; rw [pow_zero, LineBundle.one_regAt] at hs
      exact Sheets.RegAt.congr hs (hn.mono fun _ hy => by rw [α,hy,pow_zero,one_mul])
    exact (X.𝒪.sheets.regAt_zero x).congr (hn.mono fun _ hy => by rw [α,hy,zero_pow h,zero_mul]; rfl))

def sch : LogSch where
  X := X
  log := prelog L
  isLog x := isLog (R := X.Os x)

lemma regAt {x : X} {s : (y : X) → M (X.𝒪 y)} :
    (prelog L).sheets.RegAt x s ↔
    ∃ n : ℕ, (∀ᶠ y in 𝓝 x, toAdd (s y).1 = n) ∧
      (L ^ n).RegAt x (fun y => (s y).2) :=
  (germs L).regAt_sheets

variable {L} {J : Y.Line}

def prelogMap (f : X ⟶ Y) (h : f.lineMap J = L) :
    (prelog J).Map (prelog L) f.map𝒪 where
  stalk x := map (f.map𝒪 x)
  good := Sheets.map_pull_iff.mpr fun x s hs => (regAt L).mpr (by
    obtain ⟨n,hn,hj⟩ := (regAt J).mp hs
    refine ⟨n, f.continuous.continuousAt.eventually hn, ?_⟩
    have := hj.pull f x
    rw [map_pow,h] at this
    exact this)

def schMap (f : X ⟶ Y) (h : f.lineMap J = L) : sch L ⟶ sch J :=
  ⟨f, prelogMap f h⟩

end Scheme

variable {S : Scheme.{0}} (X : SFT S) (L : X.X.Line)

def family : LogFam (.units S) := ⟨sch L, (sch L).toUnits X.π⟩

variable {X L} {Y : SFT S} {J : Y.X.Line}

def familyMap (f : X ⟶ Y) (h : f.hom.lineMap J = L) :
    family X L ⟶ family Y J :=
  ⟨schMap f.hom h, by
    rw [Category.comp_id]
    exact LogSch.toUnits_ext f.over⟩
variable (X L)

abbrev diff : DiffSh (prelog L) := (family X L).diff
abbrev ord := ((LogFam.ofSFT S).obj X).diff
abbrev cone : ModSh X.X.𝒪 := (diff X L).omega
abbrev omega : ModSh X.X.𝒪 := (ord X).omega

def incBase : (PrelogSh.units X.X.𝒪).Map (prelog L) (.id _) :=
  PrelogSh.fromUnits (sch L).isLog _

abbrev ordBase (x : X.X) :
    (Prelog.units _).Hom (Prelog.units _) (X.π.map𝒪 x) :=
  (((LogFam.ofSFT S).obj X).π.log.stalk x)

abbrev coneBase (x : X.X) :
    (Prelog.units _).Hom (log (X.X.𝒪 x)) (X.π.map𝒪 x) :=
  (family X L).π.log.stalk x

abbrev incStalk (x : X.X) :
    (Prelog.units (X.X.𝒪 x)).Hom (log _) (RingHom.id _) :=
  (incBase X L).stalk x

lemma inc_map (x : X.X) (u : (X.X.𝒪 x)ˣ) :
    (incStalk X L x).map u = (1,u) := by
  have : (log (X.X.𝒪 x)).IsLog := (sch L).isLog x
  exact this.inj (by rw [Prelog.Hom.comm]; exact u.isUnit)
    (by rw [Prelog.Hom.comm, α]; simp)

lemma coneBase_map (x : X.X) (u) :
    (coneBase X L x).map u = (1,(ordBase X x).map u) := by
  rw [← inc_map X L]
  have : (log (X.X.𝒪 x)).IsLog := (sch L).isLog x
  exact this.inj (by rw [Prelog.Hom.comm]; exact (Units.isUnit u).map _)
    (by rw [Prelog.Hom.comm, Prelog.Hom.comm, Prelog.Hom.comm]; rfl)

lemma allows : (ord X).Allows (diff X L) (incBase X L) := by
  intro x
  change (Diff.rel (ordBase X x)).Allows (Diff.rel (coneBase X L x)) (incStalk X L x)
  exact Diff.allows_rel (fun _ => Diff.rel_dx ..)
    (fun _ => by rw [inc_map, ← coneBase_map, Diff.rel_dlog])
def inc : (omega X).Hom (cone X L) :=
  (allows X L).omegaMap.toId

variable (x : X.X)

abbrev cd : Diff (log (X.X.𝒪 x)) := (diff X L).stalk x
abbrev od : Diff (Prelog.units (X.X.𝒪 x)) := (ord X).stalk x

lemma inc_dx (a) : inc X L x ((od X x).dx a) = (cd X L x).dx a :=
  (allows X L x).omegaMap_dx a

lemma inc_dlog (u) :
    inc X L x ((od X x).dlog u) = (cd X L x).dlog (1,u) := by
  rw [← inc_map X L]
  exact (allows X L x).omegaMap_dlog u

def θ : cone X L x := (cd X L x).dlog Z

lemma dlog (n : ℕ) (u) :
    (cd X L x).dlog (ofAdd n, u) = inc X L x ((od X x).dlog u) + n • θ X L x := by
  induction n with
  | zero => rw [inc_dlog, zero_smul, add_zero]; rfl
  | succ n ih =>
    have e : (ofAdd (n+1),u) = (ofAdd n,u) * (Z (R := X.X.𝒪 x)) := by simp [Z]
    rw [e, Diff.dlog_mul, ih, succ_nsmul]; exact add_assoc ..

lemma split_deriv : (cd X L x).IsDeriv (RingHom.id _)
    (fun a => ((od X x).dx a, (0 : X.X.𝒪 x)))
    (fun m => ((od X x).dlog m.2, (toAdd m.1 : ℕ))) where
  add _ _ := Prod.ext (map_add ..) (add_zero _).symm
  mul _ _ := Prod.ext (Diff.dx_mul ..) (by simp)
  log_mul _ _ := Prod.ext (Diff.dlog_mul ..) (by simp)
  α m := by
    by_cases h : toAdd m.1 = 0
    · rw [α,h,pow_zero,one_mul]
      exact Prod.ext ((od X x).dx_α m.2) (by simp)
    · rw [α,zero_pow h,zero_mul,map_zero,map_zero,zero_smul]; rfl
  const h := Prod.ext ((od X x).dx_const h) rfl
  logConst := by
    change ∀ {m}, (∃ a, (coneBase X L x).map a = m) → _
    rintro _ ⟨u,rfl⟩
    rw [coneBase_map]
    exact Prod.ext (Diff.rel_dlog (ordBase X x) u) (by simp)
  chain := fun h => False.elim h
def split : cone X L x →ₗ[X.X.𝒪 x] omega X x × X.X.𝒪 x :=
  (split_deriv X L x).lift

lemma split_dx (a) : split X L x ((cd X L x).dx a) = ((od X x).dx a,0) :=
  (split_deriv X L x).lift_dx a

lemma split_dlog (n : ℕ) (u) :
    split X L x ((cd X L x).dlog (ofAdd n,u)) = ((od X x).dlog u, (n : X.X.𝒪 x)) :=
  (split_deriv X L x).lift_dlog _

lemma split_θ : split X L x (θ X L x) = (0,1) := by
  rw [θ,Z,split_dlog,Diff.dlog_one,Nat.cast_one]

lemma split_inc (m : omega X x) : split X L x (inc X L x m) = (m,0) := by
  have e : (split X L x).comp (inc X L x) = LinearMap.inl _ _ _ := by
    refine Diff.omega_ext (D := od X x) ?_ ?_
    · intro a
      rw [LinearMap.comp_apply, inc_dx, split_dx]; rfl
    intro u
    rw [LinearMap.comp_apply, inc_dlog, ← ofAdd_zero, split_dlog X L x 0, Nat.cast_zero]; rfl
  exact DFunLike.congr_fun e m
lemma decomposition (v : cone X L x) :
    v = inc X L x (split X L x v).1 + (split X L x v).2 • θ X L x := by
  let g := (inc X L x).coprod ((LinearMap.toSpanSingleton (X.X.𝒪 x) _ (θ X L x)))
  have e : LinearMap.id = g.comp (split X L x) := by
    refine Diff.omega_ext (D := cd X L x) ?_ ?_
    · intro a
      rw [LinearMap.comp_apply, split_dx, LinearMap.id_apply]
      dsimp only [g]
      rw [LinearMap.coprod_apply, inc_dx, map_zero, add_zero]
    rintro ⟨m,u⟩
    rw [← ofAdd_toAdd m, LinearMap.comp_apply, split_dlog, LinearMap.id_apply]
    dsimp only [g]
    rw [LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, Nat.cast_smul_eq_nsmul, dlog]
  exact DFunLike.congr_fun e v
def proj : cone X L x →ₗ[X.X.𝒪 x] X.X.𝒪 x :=
  (LinearMap.snd ..).comp (split X L x)

lemma proj_inc (v) : proj X L x (inc X L x v) = 0 :=
  congrArg Prod.snd (split_inc X L x v)

lemma proj_exact : Function.Exact (inc X L x) (proj X L x) := by
  intro v
  constructor
  · intro h; change (split X L x v).2 = 0 at h
    have e := decomposition X L x v
    rw [h, zero_smul, add_zero] at e
    exact ⟨_,e.symm⟩
  rintro ⟨w,rfl⟩; exact proj_inc ..

def localTheta (u : (X.X.𝒪 x)ˣ) : cone X L x :=
  (cd X L x).dlog (ofAdd 1,u)

lemma regAt_localTheta {u : X.X.Rawˣ} (hu : L.RegAt x (u : X.X.Raw)) :
    (cone X L).RegAt x (fun y => localTheta X L y (unitAt y u)) :=
  (diff X L).map_dlog.regAt ((regAt L).mpr
    ⟨1, Eventually.of_forall (fun _ => rfl), by rw [pow_one]; exact hu⟩)

lemma proj_localTheta (u) : proj X L x (localTheta X L x u) = 1 :=
  (congrArg Prod.snd (split_dlog X L x 1 u)).trans (Nat.cast_one)

/-- Euler functional. -/
def η : (cone X L).Hom X.X.𝒪.self where
  stalk x := proj X L x
  good := Sheets.map_of_regAt (by
    intro x s hs
    obtain ⟨u,hu⟩ := L.exists_frame x
    obtain ⟨a,ha,e⟩ := X.X.𝒪.sheets.exists_regAt (proj X L x (s x))
    obtain ⟨w,ew⟩ := (proj_exact X L x
      (s x - a x • localTheta X L x (unitAt x u))).mp (by
        rw [map_sub,map_smul,proj_localTheta,smul_eq_mul,mul_one,e,sub_self])
    obtain ⟨b,hb,eb⟩ := (omega X).sheets.exists_regAt w
    refine ha.congr ?_
    have hEq := ((inc X L).regAt hb).eventuallyEq
      (hs.sub (ha.smul (regAt_localTheta X L x hu)))
      (show inc X L x (b x) = s x - _ by rw [eb,ew]; rfl)
    refine hEq.mono fun y hy => ?_
    have hy' := congrArg (proj X L y) (show inc X L y (b y) =
      s y - a y • localTheta X L y (unitAt y u) from hy)
    rw [proj_inc,map_sub,map_smul,proj_localTheta,smul_eq_mul,mul_one] at hy'
    exact (sub_eq_zero.mp hy'.symm).symm)

lemma η_θ : η X L x (θ X L x) = (1 : X.X.𝒪 x) :=
  congrArg Prod.snd (split_θ X L x)

lemma η_surj : Function.Surjective (η X L x) := by
  intro a
  change X.X.𝒪 x at a
  exact ⟨a • θ X L x, by rw [map_smul,η_θ]; exact mul_one a⟩

lemma inc_inj : Function.Injective (inc X L x) :=
  Function.LeftInverse.injective (g := fun v => (split X L x v).1)
    (fun _ => congrArg Prod.fst (split_inc ..))

/-- Cone differential of a degree-one element. -/
def δ (a : X.X.𝒪 x) : cone X L x :=
  (show cone X L x from (cd X L x).dx a) + a • θ X L x

lemma δ_unit (u : (X.X.𝒪 x)ˣ) :
    δ X L x u = u.val • localTheta X L x u := by
  rw [δ, localTheta, dlog, one_smul, smul_add, ← map_smul, ← inc_dx]
  exact congrArg (fun v => inc X L x v + _) ((od X x).dx_α u)

lemma η_δ (a) : η X L x (δ X L x a) = a := by
  change proj X L x _ = _
  rw [δ,map_add,← inc_dx,proj_inc,zero_add,map_smul,
    show proj X L x (θ X L x) = 1 from η_θ .., smul_eq_mul, mul_one]

lemma δ_frame (u : (X.X.𝒪 x)ˣ) (a : X.X.𝒪 x) :
    u⁻¹.val • δ X L x a =
      (show cone X L x from (cd X L x).dx (u⁻¹.val * a)) +
        (u⁻¹.val * a) • localTheta X L x u := by
  obtain ⟨b,rfl⟩ : ∃ b, a = u.val * b := ⟨u⁻¹.val * a, by simp⟩
  rw [← mul_assoc, Units.inv_mul, one_mul, δ, Diff.dx_mul, mul_comm _ b, mul_smul, add_assoc,
    ← smul_add, ← δ, δ_unit, smul_comm b, ← smul_add, ← mul_smul, Units.inv_mul,one_smul]

lemma regAt_δ {a : X.X.Raw} (ha : L.RegAt x a) :
    ((cone X L).twist L).RegAt x (fun y => δ X L y (a y)) := by
  obtain ⟨u,hu⟩ := L.exists_frame x
  have hs := hu.frame_iff.mp ha
  refine hu.twist_iff.mpr (Sheets.RegAt.congr
    (((diff X L).map_dx.regAt hs).add (hs.smul (regAt_localTheta X L x hu))) ?_)
  exact Eventually.of_forall (fun y => (δ_frame X L y (unitAt y u) _).symm)
variable {X L}

def coneMap (f : X ⟶ Y) (h : f.hom.lineMap J = L) :
    ModSh.Map f.hom.map𝒪 (cone Y J) (cone X L) :=
  (LogFam.Map.allows (familyMap f h)).omegaMap

def omegaMap (f : X ⟶ Y) :
    ModSh.Map f.hom.map𝒪 (omega Y) (omega X) :=
  (LogFam.Map.allows ((LogFam.ofSFT S).map f)).omegaMap

variable (f : X ⟶ Y) (h : f.hom.lineMap J = L)

lemma omegaMap_dx (a) :
    omegaMap f x ((od Y (f.hom x)).dx a) = (od X x).dx (f.hom.map𝒪 x a) :=
  (LogFam.Map.allows ((LogFam.ofSFT S).map f) x).omegaMap_dx _

set_option backward.isDefEq.respectTransparency.types false in
lemma coneMap_dx (a) :
    coneMap f h x ((cd Y J (f.hom x)).dx a) = (cd X L x).dx (f.hom.map𝒪 x a) :=
  (LogFam.Map.allows (familyMap f h) x).omegaMap_dx _

set_option backward.isDefEq.respectTransparency.types false in
lemma coneMap_θ :
    coneMap f h x (θ Y J (f.hom x)) = θ X L x := by
  refine ((LogFam.Map.allows (familyMap f h) x).omegaMap_dlog Z).trans ?_
  change (cd X L x).dlog (ofAdd 1, Units.map (f.hom.map𝒪 x).toMonoidHom 1) = _
  rw [map_one (Units.map _)]; rfl

lemma coneMap_δ (a) :
    coneMap f h x (δ Y J (f.hom x) a) = δ X L x (f.hom.map𝒪 x a) := by
  rw [δ,δ,map_add,map_smulₛₗ,coneMap_θ,coneMap_dx]
@[elab_as_elim] lemma omega_induction {p : omega X x → Prop} (m : omega X x)
    (dx : ∀ a, p ((od X x).dx a))
    (add : ∀ v w, p v → p w → p (v+w))
    (smul : ∀ (a : X.X.𝒪 x) v, p v → p (a • v)) : p m := by
  refine Diff.omega_induction (D := od X x) m dx ?_ add smul
  intro u
  change (X.X.𝒪 x)ˣ at u
  have hu : (od X x).dx u = u.val • (od X x).dlog u := (od X x).dx_α u
  have := smul u⁻¹.val _ (dx u)
  rwa [hu, ← mul_smul, Units.inv_mul, one_smul] at this

lemma coneMap_inc (m) :
    coneMap f h x (inc Y J (f.hom x) m) = inc X L x (omegaMap f x m) := by
  induction m using omega_induction with
  | dx => rw [inc_dx, coneMap_dx, omegaMap_dx, inc_dx]
  | add _ _ ih jh => rw [map_add,map_add,map_add,map_add,ih,jh]
  | smul _ _ ih => rw [map_smul,map_smulₛₗ,map_smulₛₗ,map_smul,ih]

end OAI.NumberTheory.Transcendence.Hollow
