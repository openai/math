module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLQuatArithmetic
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLQuatMatch


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

theorem Dq.NrdSurjective.assemblyStep [QA.HilbertTheory] : Dq.NrdSurjective :=
  fun q => Dq.surjective_nrd q (QA.RatCase.padic q)

namespace JL

/-! ## Orbital formalism -/

variable {G : Type} [Group G]

/-- A slot presentation for a fixed point set. The space X is
presented as a quotient of W × G by the diagonal action of Γ.
We consider fixed points at level J for the correspondence
associated to a and K. The contributing conjugacy classes in Γ
are to belong to a family indexed without repetition by I,
for which fixed points in W are unique. -/
structure Presentation (Γ W X I : Type) [Group Γ] [MulAction G X]
    (J : Subgroup G) (a : G) (K : Subgroup G) where
  act : Γ → W → W
  act_mul (γ δ) (z) : act (γ*δ) z = act γ (act δ z)
  diag : Γ →* G
  inj : Function.Injective diag
  mk' : W → G → X
  smul g z x : g • mk' z x = mk' z (x * g⁻¹)
  surj t : ∃ z x, mk' z x = t
  eq {z z' x x'} : mk' z x = mk' z' x' ↔ ∃ γ, z' = act γ z ∧ x' = diag γ * x
  le : J ≤ K
  twisted g : g ∈ J → a⁻¹ * g * a ∈ K
  neat : Neat X K
  rep : I → Γ
  unique i : ∃! z, act (rep i) z = z
  separate {i j} (t : Γ) : rep i * t = t * rep j → i = j
  covers {γ z x} : act γ z = z → InSlot (diag γ) a K x →
    ∃ i t, rep i * t = t * γ

namespace Presentation

variable {Γ W X I : Type} [Group Γ] [MulAction G X] {J : Subgroup G} {a : G} {K : Subgroup G}
  (P : Presentation Γ W X I J a K)

theorem orb {z z' x y} {L : Subgroup G} :
    Orb.mk L (P.mk' z x) = Orb.mk L (P.mk' z' y) ↔
    ∃ γ, z = P.act γ z' ∧ x⁻¹ * P.diag γ * y ∈ L := by
  rw [eq_comm, Orb.mk_eq_mk]
  simp only [P.smul, P.eq]
  constructor
  · rintro ⟨g,hg,γ,h,rfl⟩
    exact ⟨γ,h, by convert hg using 1; group⟩
  · rintro ⟨γ,h,hg⟩
    exact ⟨_,hg,γ,h,by group⟩

def point (i : I) := (P.unique i).exists.choose

theorem fixed (i : I) : P.act (P.rep i) (P.point i) = P.point i :=
  (P.unique i).exists.choose_spec

abbrev Slot (i : I) (x : G) : Prop :=
  InSlot (P.diag (P.rep i)) a K x

def param {i x} (h : P.Slot i x) : Fix X J a K :=
  ⟨Orb.mk J (P.mk' (P.point i) x), _, rfl, by
    rw [P.smul, inv_inv, P.orb]
    refine ⟨P.rep i,(P.fixed i).symm,?_⟩
    simpa [Slot,InSlot,mul_assoc] using h⟩

theorem exists_param (p : Fix X J a K) : ∃ i x, ∃ h : P.Slot i x, P.param h = p := by
  obtain ⟨_,t,rfl,ht⟩ := p
  obtain ⟨z,x,rfl⟩ := P.surj t
  rw [P.smul, inv_inv, P.orb] at ht
  obtain ⟨γ,h,k⟩ := ht
  have s : InSlot (P.diag γ) a K x := by simpa [InSlot,mul_assoc] using k
  obtain ⟨i,t,e⟩ := P.covers h.symm s
  have s' : P.Slot i (P.diag t * x) := by
    rw [Slot, InSlot, show P.rep i = (t * γ) * t⁻¹ by rw [← e,mul_inv_cancel_right],
      map_mul, map_mul,map_inv]
    unfold InSlot at s
    convert s using 1; group
  refine ⟨_, _, s', Subtype.ext (P.orb.mpr ⟨t, ?_, by rw [mul_assoc,inv_mul_cancel]; exact one_mem _⟩)⟩
  exact (P.unique i).unique (P.fixed i) (by rw [← P.act_mul, e,P.act_mul, ← h])

private theorem cancel {γ δ z x y}
    (hz : P.act γ z = P.act δ z)
    (h : x⁻¹ * P.diag γ * y ∈ K)
    (k : x⁻¹ * P.diag δ * y ∈ K) : γ = δ := by
  let v := P.diag γ * y
  let w := P.diag δ * y
  have m : w⁻¹*v ∈ K := by
    convert mul_mem (inv_mem k) h using 1
    unfold v w; group
  have e := P.neat (P.mk' (P.act γ z) v) _ m (by
    rw [P.smul, mul_inv_rev, inv_inv, mul_inv_cancel_left]
    exact (P.eq.mpr ⟨δ,hz,rfl⟩).symm.trans (P.eq.mpr ⟨γ,rfl,rfl⟩))
  exact P.inj (mul_right_cancel (show v = w from (inv_mul_eq_one.mp e).symm))

theorem param_eq {i x j y} (s : P.Slot i x) (t : P.Slot j y) :
    P.param s = P.param t ↔
    ∃ u, P.rep i * u = u * P.rep j ∧ x⁻¹ * P.diag u * y ∈ J := by
  rw [Subtype.ext_iff]
  unfold param
  dsimp only
  rw [P.orb]
  constructor
  · rintro ⟨u,hz,h⟩
    refine ⟨u, P.cancel (z := P.point j) (x := x*a) (y := y) ?_ ?_ ?_, h⟩
    · rw [P.act_mul, P.act_mul, P.fixed, ← hz, P.fixed]
    · rw [map_mul]
      convert K.mul_mem s (P.le h) using 1; group
    · rw [map_mul]
      convert K.mul_mem (P.twisted _ h) t using 1; group
  · rintro ⟨u,e,h⟩
    exact ⟨u, (P.unique i).unique (P.fixed i)
      (by rw [← P.act_mul, e,P.act_mul, P.fixed]), h⟩

theorem index_eq {i x j y} {s : P.Slot i x} {t : P.Slot j y}
    (e : P.param s = P.param t) : i = j := by
  obtain ⟨u,h,_⟩ := (P.param_eq s t).mp e
  exact P.separate u h

def Related (i : I) (x y : G) : Prop :=
  ∃ t, P.rep i * t = t * P.rep i ∧ x⁻¹ * P.diag t * y ∈ J

private theorem equiv_of_rel {A B : Type} (R : A → B → Prop)
    (total : ∀ x, ∃ y, R x y) (onto : ∀ y, ∃ x, R x y)
    (eq : ∀ {x y u v}, R x y → R u v → (x = u ↔ y = v)) :
    Nonempty (A ≃ B) := by
  choose f h using total
  refine ⟨Equiv.ofBijective f ⟨fun _ _ => (eq (h _) (h _)).mpr, fun y => ?_⟩⟩
  obtain ⟨x,r⟩ := onto y
  exact ⟨x, (eq (h x) r).mp rfl⟩

variable {G' Γ' W' X' : Type} [Group G'] [Group Γ'] [MulAction G' X']
  {J' : Subgroup G'} {a' : G'} {K' : Subgroup G'}

theorem compare (F : Presentation Γ' W' X' (Bool × I) J' a' K')
    (link : ∀ b i, ∃ r : G' → G → Prop,
      (∀ x, F.Slot (b,i) x ↔ ∃ y, r x y) ∧
      (∀ y, P.Slot i y ↔ ∃ x, r x y) ∧
      ∀ x y u v, r x y → r u v →
        (F.Related (b,i) x u ↔ P.Related i y v)) :
    Nonempty (Fix X' J' a' K' ≃ Bool × Fix X J a K) := by
  choose r l m e using link
  apply equiv_of_rel (fun p q =>
    ∃ b i x y, ∃ s : F.Slot (b,i) x, ∃ t : P.Slot i y,
      r b i x y ∧ p = F.param s ∧ q = (b,P.param t))
  · intro p
    obtain ⟨⟨b,i⟩,x,s,rfl⟩ := F.exists_param p
    obtain ⟨y,h⟩ := (l ..).mp s
    exact ⟨_,_,_,_,_,s,(m ..).mpr ⟨_,h⟩,h,rfl,rfl⟩
  · rintro ⟨b,p⟩
    obtain ⟨i,y,t,rfl⟩ := P.exists_param p
    obtain ⟨x,h⟩ := (m b ..).mp t
    exact ⟨_,_,_,_,_,(l ..).mpr ⟨_,h⟩,t,h,rfl,rfl⟩
  · rintro _ _ _ _ ⟨b,i,x,y,s,t,h,rfl,rfl⟩ ⟨c,j,u,v,s',t',k,rfl,rfl⟩
    rw [Prod.mk.injEq]
    constructor
    · intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (F.index_eq eq)
      exact ⟨rfl, (P.param_eq ..).mpr ((e _ _ _ _ _ _ h k).mp ((F.param_eq ..).mp eq))⟩
    · rintro ⟨rfl,eq⟩
      obtain rfl := P.index_eq eq
      exact (F.param_eq ..).mpr ((e _ _ _ _ _ _ h k).mpr ((P.param_eq ..).mp eq))

end Presentation

/-! ## Rational conjugacy classes -/

namespace Match

open CH UpperHalfPlane

variable {S : Finset Nat.Primes}

def LocallyElliptic (S : Finset Nat.Primes) (p : ℚ × ℚ) : Prop :=
  ∀ q ∈ S, ¬ IsSquare ((disc p : ℚ) : ℚ_[q])

theorem LocallyElliptic.ne {p} (h : LocallyElliptic S p) (hs : S.Nonempty) :
    disc p ≠ 0 := by
  obtain ⟨q,hq⟩ := hs
  intro e
  exact h q hq (by simp [e])

@[ext] structure Class (S : Finset Nat.Primes) where
  p : ℚ × ℚ
  neg : disc p < 0
  ell : LocallyElliptic S p

abbrev cpG (γ : GLQr) := (matrix ℚ).cp γ.val.val

open Matrix.GeneralLinearGroup

theorem disc_real (γ : GLQr) :
    disc ((matrix ℝ).cp (GLQr.real γ).val) = Rat.castHom ℝ (disc (cpG γ)) := by
  rw [map_disc,cpG,← cp_matrix_map]
  exact congrArg (disc ∘ (matrix ℝ).cp) (Matrix.ext (GLQr.real_entry γ))

theorem neg_of_fixed {γ : GLQr} {z : ℍ} (h : GLQr.real γ • z = z)
    (hne : disc (cpG γ) ≠ 0) :
    disc (cpG γ) < 0 := by
  have he := disc_real γ
  have reg : GLQr.real γ ∉ Subgroup.center _ := by
    rw [center_eq_range_scalar]
    rintro ⟨a,ha⟩
    rw [← ha, coe_scalar, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
      CH.disc_cp_scalar] at he
    exact ((map_ne_zero _).mpr hne) he.symm
  have ell := isElliptic_of_exists_smul_eq_self (GLQr.real_pos γ) reg ⟨z,h⟩
  rw [IsElliptic,Matrix.IsElliptic, Matrix.discr_fin_two] at ell
  have : ((disc (cpG γ) : ℚ) : ℝ) < 0 := he.ge.trans_lt ell
  exact_mod_cast this

theorem fixed_unique (γ : GLQr) (h : disc (cpG γ) < 0) :
    ∃! z : ℍ, GLQr.real γ • z = z := by
  have ell : IsElliptic (GLQr.real γ) := by
    rw [IsElliptic, Matrix.IsElliptic, Matrix.discr_fin_two]
    change disc ((matrix ℝ).cp _) < 0
    simpa [disc_real]
  simp [gl_smul_eq_self_iff_eq_fixedPt (GLQr.real_pos γ) ell]

namespace Class
variable (i : Class S)

abbrev GLQ := GL (Fin 2) ℚ

theorem exists_mat : ∃ g : GLQ, (matrix ℚ).cp g.val = i.p := by
  have h : IsUnit (companion i.p) := by
    rw [(matrix ℚ).isUnit_iff,isUnit_iff_ne_zero]
    exact (congrArg Prod.snd (cp_companion i.p)).trans_ne (pos_of_disc_neg i.neg).ne'
  exact ⟨h.unit,cp_companion i.p⟩

def mat : GLQ := i.exists_mat.choose

theorem mat_cp : (matrix ℚ).cp i.mat.val = i.p := i.exists_mat.choose_spec

def sign : Bool → GLQ
  | false => 1
  | true =>
    (show IsUnit (!![-1,0;0,1] : M2 ℚ) by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]; norm_num).unit

abbrev detQ : GLQ →* ℚ := (Units.coeHom ℚ).comp Matrix.GeneralLinearGroup.det

theorem sign_det (b) : detQ (sign b) = if b then -1 else 1 := by
  cases b
  · exact map_one detQ
  · change Matrix.det (sign true).val = -1
    simp [sign, Matrix.det_fin_two]

theorem cp_signed (b) :
    (matrix ℚ).cp (sign b * i.mat * (sign b)⁻¹).val = i.p :=
  ((matrix ℚ).cp_conj ..).trans i.mat_cp

def gamma (i : Class S) (b : Bool) : GLQr :=
  ⟨_, (pos_of_disc_neg i.neg).trans_eq (congrArg Prod.snd (i.cp_signed b)).symm⟩

theorem cp_gamma (b) : cpG (i.gamma b) = i.p := i.cp_signed b

theorem conjugate {γ : GLQr} (h : cpG γ = i.p) :
    ∃ b t, i.gamma b * t = t * γ := by
  obtain ⟨u,hu⟩ := matrix_conjugacy ℚ i.mat γ.val
    (by rw [i.mat_cp]; exact i.neg.ne) (i.mat_cp.trans h.symm)
  rw [mul_assoc,inv_mul_eq_iff_eq_mul] at hu
  have hn : detQ u ≠ 0 := (Matrix.GeneralLinearGroup.det u).ne_zero
  obtain ⟨b,hb⟩ : ∃ b, 0 < detQ (sign b * u) := by
    simp only [map_mul,sign_det]
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨true,by simpa⟩
    · exact ⟨false,by simpa⟩
  refine ⟨b, ⟨sign b * u, hb⟩, Subtype.ext ?_⟩
  change sign b * i.mat * _ * (sign b * u) = sign b * u * γ.val
  rw [mul_assoc,inv_mul_cancel_left,mul_assoc,hu,mul_assoc]

theorem sign_unique {b c} {t} (h : i.gamma b * t = t * i.gamma c) : b = c := by
  have e := congrArg Subtype.val h
  change sign b * i.mat * (sign b)⁻¹ * t.val = t.val * (sign c * i.mat * (sign c)⁻¹) at e
  have comm : Commute i.mat ((sign b)⁻¹ * t.val * sign c) := by
    unfold Commute SemiconjBy
    convert congrArg (fun x => (sign b)⁻¹ * x * sign c) e using 1 <;> group
  have pos : 0 < detQ ((sign b)⁻¹ * t.val * sign c) :=
    (matrix ℚ).pos_commute (x := i.mat.val) (by rw [i.mat_cp]; exact i.neg)
      (congrArg Units.val comm.eq)
  have pt : 0 < detQ t.val := t.property
  have hinv : detQ (sign b)⁻¹ = (detQ (sign b))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel,map_one])
  rw [map_mul,map_mul,hinv,sign_det,sign_det] at pos
  cases b <;> cases c <;> first | rfl | (simp at pos; exact (pt.not_gt pos).elim)

end Class

/-! ## Presentation data -/

structure Data (S : Finset Nat.Primes) where
  nonempty : S.Nonempty
  D : Definite S
  a : GLAd.Away S
  L : Subgroup (GLAd.Away S)
  J : Subgroup (GLAd.Away S)
  le : J ≤ L
  conj : ∀ x ∈ J, a⁻¹ * x * a ∈ L
  g : (q : S) → GLq q
  K : (q : S) → Subgroup (GLq q)
  d : DR S
  H : (q : S) → Subgroup (Dq q)
  matched : ∀ q, Match (g q) (K q) (d q) (H q)
  neatG : Neat Y (levG L K)
  neatD : Neat (Z D.Γ) (levD L H)

variable (S) in
abbrev pr : GLAd →* GLAd.Away S := R.prAway GLq.K S

abbrev loc (q : Nat.Primes) : GLAd →* GLq q := R.eval GLq.K q

abbrev ad := GLQr.ad

theorem combine (a : GLAd.Away S) (y : (q : S) → GLq q) :
    let x := (GLAd.splitAway S).symm (a,y)
    pr S x = a ∧ ∀ q : S, loc q x = y q := by
  intro x
  have e : R.splitFinite GLq.K S x = (a,y) := (GLAd.splitAway S).apply_symm_apply (a,y)
  rw [Prod.ext_iff, R.splitFinite_fst] at e
  refine ⟨e.1, fun q => ?_⟩
  rw [loc,R.eval_apply,← R.splitFinite_snd, e.2]

theorem memG {x L K} :
    x ∈ levG (S := S) L K ↔ pr S x ∈ L ∧ ∀ q : S, loc q x ∈ K q := by
  change R.splitFinite GLq.K S x ∈ L.prod (Subgroup.pi Set.univ K) ↔ _
  simp [Subgroup.mem_prod,Subgroup.mem_pi,loc,pr]

theorem memD {x L H} :
    x ∈ levD (S := S) L H ↔ x.1 ∈ L ∧ ∀ q, x.2 q ∈ H q := by
  simp [levD,Subgroup.mem_prod,Subgroup.mem_pi]

abbrev inc (q : Nat.Primes) : M2 ℚ →ₐ[ℚ] M2 ℚ_[q] :=
  (Algebra.ofId ℚ ℚ_[q]).mapMatrix

theorem loc_ad_val (q : Nat.Primes) (γ : GLQr) :
    (loc q (ad γ)).val = inc q γ.val.val := by
  rw [loc,R.eval_apply]
  exact Matrix.ext (GLQr.ad_entry γ q)

theorem loc_ad_cp (q : Nat.Primes) (γ : GLQr) :
    (matrix ℚ_[q]).cp (loc q (ad γ)).val =
      (cpG γ).map (algebraMap ℚ ℚ_[q]) (algebraMap ℚ ℚ_[q]) := by
  rw [loc_ad_val]
  exact cp_matrix_map ..

namespace Data

variable (T : Data S)

def f := (GLAd.splitAway S).symm (T.a,T.g)

theorem slotG {x γ} :
    InSlot (ad γ) T.f (levG T.L T.K) x ↔
    InSlot (pr S (ad γ)) T.a T.L (pr S x) ∧
    ∀ q : S, InSlot (loc q (ad γ)) (T.g q) (T.K q) (loc q x) := by
  simp only [InSlot,memG,map_mul,map_inv,f,(combine _ _).1,(combine _ _).2]

theorem slotD {x δ} :
    InSlot (T.D.diag δ) (T.a,T.d) (levD T.L T.H) x ↔
    InSlot (T.D.away δ) T.a T.L x.1 ∧
    ∀ q : S, InSlot (T.D.ramU q q.property δ) (T.d q) (T.H q) (x.2 q) :=
  memD

theorem ellG {x γ} (h : InSlot (ad γ) T.f (levG T.L T.K) x) :
    LocallyElliptic S (cpG γ) := by
  intro q hq
  have reg := (T.matched ⟨q,hq⟩).regular_K _ ((T.slotG.mp h).2 ⟨q,hq⟩)
  rw [mul_inv_cancel_left] at reg
  change ¬ IsSquare (algebraMap ℚ ℚ_[q] _)
  rw [map_disc, ← loc_ad_cp, ← (matrix ℚ_[q]).cp_conj' (loc q x)]
  exact reg

theorem ellD {x δ} (h : InSlot (T.D.diag δ) (T.a,T.d) (levD T.L T.H) x) :
    LocallyElliptic S (T.D.ch.cp δ.val) := by
  intro q hq
  have reg := (T.matched ⟨q,hq⟩).regular_H _ ((T.slotD.mp h).2 ⟨q,hq⟩)
  rw [mul_inv_cancel_left] at reg
  change ¬ IsSquare (algebraMap ℚ ℚ_[q] _)
  rw [map_disc, ← T.D.ram_cp q hq, ← T.D.ramU_val,
    ← (Dq.ch q).cp_conj' (x.2 ⟨q,hq⟩)]
  exact reg

def modular : Presentation GLQr ℍ Y (Bool × Class S) (levG T.J T.K) T.f (levG T.L T.K) where
  act γ z := GLQr.real γ • z
  act_mul γ δ z := by rw [map_mul,mul_smul]
  diag := ad
  inj := GLQr.injective_ad
  mk' := Y.mk
  smul := Y.smul_mk
  surj := Y.mk_surjective
  eq := Y.mk_eq_mk
  le := fun _ h => ⟨T.le h.1,h.2⟩
  twisted x h := by
    rw [memG] at h
    simp only [memG,map_mul,map_inv,f,(combine _ _).1,(combine _ _).2]
    exact ⟨T.conj _ h.1, fun q =>
      (Subgroup.mem_normalizer_iff''.mp (T.matched q).normal_K _).mp (h.2 q)⟩
  neat := T.neatG
  rep i := i.2.gamma i.1
  unique i := fixed_unique _ (by rw [i.2.cp_gamma]; exact i.2.neg)
  separate := by
    rintro ⟨b,i⟩ ⟨c,j⟩ t h
    have e : i.gamma b = t * j.gamma c * t⁻¹ := by rw [← h,mul_inv_cancel_right]
    have : i = j := Class.ext (by
      rw [← i.cp_gamma b,← j.cp_gamma c,e]
      exact (matrix ℚ).cp_conj t.val _)
    subst j
    exact Prod.ext (i.sign_unique h) rfl
  covers {γ z x} hz hx := by
    have ell := T.ellG hx
    let i : Class S := ⟨cpG γ, neg_of_fixed hz (ell.ne T.nonempty), ell⟩
    obtain ⟨b,t,e⟩ := i.conjugate (γ := γ) rfl
    exact ⟨(b,i),t,e⟩

variable [QA.HilbertTheory]

def delta (i : Class S) : T.D.Aˣ :=
  (T.D.represents i.p i.neg i.ell).choose

theorem cp_delta (i : Class S) : T.D.ch.cp (T.delta i).val = i.p :=
  (T.D.represents i.p i.neg i.ell).choose_spec

def definite : Presentation T.D.Aˣ Unit (Z T.D.Γ) (Class S)
    (levD T.J T.H) (T.a,T.d) (levD T.L T.H) where
  act _ z := z
  act_mul _ _ _ := rfl
  diag := T.D.diag
  inj := T.D.diag_injective
  mk' _ := Z.mk T.D.Γ
  smul g _ x := Z.smul_mk g x
  surj t := ⟨(), Z.mk_surjective t⟩
  eq := by
    rintro ⟨⟩ ⟨⟩ x y
    rw [Z.mk_eq_mk]
    constructor
    · rintro ⟨δ,h⟩; exact ⟨δ,rfl,by rw [h,inv_mul_cancel_right]⟩
    · rintro ⟨δ,-,rfl⟩; exact ⟨δ,by rw [mul_inv_cancel_right]⟩
  le := fun _ h => ⟨T.le h.1,h.2⟩
  twisted x h := by
    rw [memD] at *
    exact ⟨T.conj _ h.1, fun q =>
      (Subgroup.mem_normalizer_iff''.mp (T.matched q).normal_H _).mp (h.2 q)⟩
  neat := T.neatD
  rep := T.delta
  unique _ := ⟨(),rfl,fun _ _ => rfl⟩
  separate {i j} t h := Class.ext (by
    have e : T.delta i = t * T.delta j * t⁻¹ := by rw [← h,mul_inv_cancel_right]
    rw [← T.cp_delta i, ← T.cp_delta j,e,T.D.ch.cp_conj])
  covers {δ z x} _ hx := by
    have ell := T.ellD hx
    let i : Class S := ⟨_, T.D.ch.disc_neg_of_pos T.D.det_pos (ell.ne T.nonempty), ell⟩
    obtain ⟨t,e⟩ := T.D.conjugacy (T.delta i) δ
      (by rw [T.cp_delta]; exact i.neg.ne) (T.cp_delta i)
    rw [mul_assoc,inv_mul_eq_iff_eq_mul] at e
    exact ⟨i,t,e⟩

end Data

/-! ## Conjugacy in the away factor -/

open Filter

abbrev charAt (q : Nat.Primes) (x : GLq q) := (matrix ℚ_[q]).cp x.val

theorem integral_conjugacy (q : Nat.Primes) (x y : GLq q)
    (hd : ‖disc (charAt q x)‖ = 1)
    (h : charAt q x = charAt q y)
    (hx : x ∈ GLq.K q) (hy : y ∈ GLq.K q) :
    ∃ u ∈ GLq.K q, x*u = u*y := by
  have lift (x) (hx : x ∈ GLq.K q) : ∃ t, GLq.incl q t = x :=
    ⟨_,GLq.incl_integral q ⟨x,hx⟩⟩
  obtain ⟨a,rfl⟩ := lift x hx
  obtain ⟨b,rfl⟩ := lift y hy
  let f := PadicInt.Coe.ringHom (p := q)
  have cp (z) : charAt q (GLq.incl q z) =
      Prod.map f f ((matrix _).cp z.val) :=
    (congrArg (matrix _).cp (Matrix.ext (GLq.incl_apply q z))).trans (cp_matrix_map f z.val)
  rw [cp, ← map_disc] at hd
  rw [cp,cp] at h
  have hi : Function.Injective f := fun _ _ => Subtype.ext
  obtain ⟨g,e⟩ := matrix_conj (x := a.val) (PadicInt.isUnit_iff.mpr hd)
    (Prod.map_injective.mpr ⟨hi,hi⟩ h)
  refine ⟨GLq.incl q g, ?_, ?_⟩
  · rw [← GLq.coe_integral_symm]
    exact Subtype.property _
  · rw [← map_mul, ← map_mul]; exact congrArg _ (Units.ext e)

/-- Away evaluation ignoring S. -/
def ev (S : Finset Nat.Primes) (q : Nat.Primes) : GLAd.Away S →* GLq q :=
  (loc q).comp (GLAd.Away S).subtype

theorem ev_eq (x : GLAd.Away S) (q) : ev S q x = x.val q := R.eval_apply ..

theorem away_ext {x y : GLAd.Away S} (h : ∀ q ∉ S, ev S q x = ev S q y) : x = y := by
  refine Subtype.ext (RestrictedProduct.ext _ _ (fun q => ?_))
  by_cases hq : q ∈ S
  · rw [R.away_apply _ hq, R.away_apply _ hq]
  rw [← ev_eq,← ev_eq]
  exact h q hq

theorem ev_pr (x : GLAd) (q) (h : q ∉ S) : ev S q (pr S x) = loc q x := by
  rw [ev_eq, loc, R.eval_apply]
  exact R.prAway_apply_notMem _ h x

theorem away_conjugacy (x y : GLAd.Away S)
    (hne : ∀ q ∉ S, disc (charAt q (ev S q x)) ≠ 0)
    (he : ∀ᶠ q in cofinite, ‖disc (charAt q (ev S q x))‖ = 1)
    (hs : ∀ q ∉ S, charAt q (ev S q x) = charAt q (ev S q y)) :
    ∃ u, x*u = u*y := by
  have int (z : GLAd.Away S) : ∀ᶠ q in cofinite, ev S q z ∈ GLq.K q := by
    simp only [ev_eq]; exact z.val.property
  let Good q := q ∉ S ∧ ‖disc (charAt q (ev S q x))‖ = 1 ∧
    ev S q x ∈ GLq.K q ∧ ev S q y ∈ GLq.K q
  have good : ∀ᶠ q in cofinite, Good q :=
    (show ∀ᶠ q in cofinite, q ∉ S from S.finite_toSet.compl_mem_cofinite).and (he.and ((int x).and (int y)))
  have aux (q) : ∃ g, (q ∉ S → ev S q x * g = g * ev S q y) ∧ (Good q → g ∈ GLq.K q) := by
    by_cases h : Good q
    · obtain ⟨g,hg,e⟩ := integral_conjugacy q _ _ h.2.1 (hs q h.1) h.2.2.1 h.2.2.2
      exact ⟨g, fun _ => e, fun _ => hg⟩
    simp only [h, IsEmpty.forall_iff, and_true]
    by_cases hq : q ∈ S
    · exact ⟨1,fun hh => (hh hq).elim⟩
    obtain ⟨g,e⟩ := matrix_conjugacy _ _ _ (hne q hq) (hs q hq)
    rw [mul_assoc,inv_mul_eq_iff_eq_mul] at e
    exact ⟨g, fun _ => e⟩
  choose g e h using aux
  let a : GLAd := ⟨g, good.mono (fun q => h q)⟩
  refine ⟨pr S a, away_ext (fun q hq => ?_)⟩
  have ha : loc q a = g q := by
    rw [loc, R.eval_apply]
    rfl
  rw [map_mul, map_mul, ev_pr a q hq, ha]
  exact e q hq

variable (D : Definite S)

theorem ev_away (δ : D.Aˣ) (q) (h : q ∉ S) :
    ev S q (D.away δ) = D.splitU q h δ := by rw [ev_eq, D.away_apply _ q h]

theorem away_bridge (γ : GLQr) (δ : D.Aˣ)
    (hne : disc (cpG γ) ≠ 0)
    (same : cpG γ = D.ch.cp δ.val) :
    ∃ u, pr S (ad γ) * u = u * D.away δ := by
  have hd (q) (h : q ∉ S) :
      disc (charAt q (ev S q (pr S (ad γ)))) = algebraMap ℚ ℚ_[q] (disc (cpG γ)) := by
    rw [ev_pr _ q h, charAt,loc_ad_cp,map_disc]
  apply away_conjugacy
  · intro q h; rw [hd q h]; exact (map_ne_zero _).mpr hne
  · filter_upwards [S.finite_toSet.compl_mem_cofinite, GLq.eventually_eq hne] with q h e
    rw [hd q h]; exact e
  · intro q h
    rw [ev_pr _ q h, ev_away _ _ q h, charAt,charAt,loc_ad_cp,D.splitU_val,D.split_cp,same]

/-! ## Corresponding centralizers -/

theorem exists_central_iff
    (γ : GLQr) (δ : D.Aˣ)
    (hne : disc (cpG γ) ≠ 0)
    (same : cpG γ = D.ch.cp δ.val)
    (P : GLQr → Prop) (Q : D.Aˣ → Prop)
    (h : ∀ (a b : ℚ) (t : GLQr) (v : D.Aˣ),
      t.val.val = a • 1 + b • γ.val.val → v.val = a • 1 + b • δ.val → (P t ↔ Q v)) :
    (∃ t, γ*t = t*γ ∧ P t) ↔ (∃ v, δ*v = v*δ ∧ Q v) := by
  have det (a b : ℚ) :
      (matrix ℚ).det (a • 1 + b • γ.val.val) = D.ch.det (a • 1 + b • δ.val) := by
    apply_fun aff a b at same
    rw [cpG, ← cp_aff, ← cp_aff] at same
    exact congrArg Prod.snd same
  have hd := show disc (D.ch.cp δ.val) ≠ 0 from same ▸ hne
  constructor
  · rintro ⟨t,e,p⟩
    obtain ⟨a,b,ht⟩ := ((matrix ℚ).commute_iff' hne).mp
      (show Commute γ.val.val t.val.val from congrArg (fun z : GLQr => z.val.val) e)
    have hv : IsUnit (a • 1 + b • δ.val) := by
      rw [D.ch.isUnit_iff, ← det, ← ht]; exact t.val.isUnit.map _
    exact ⟨hv.unit, Units.ext ((D.ch.commute_iff' hd).mpr ⟨a,b,rfl⟩), (h _ _ _ _ ht rfl).mp p⟩
  · rintro ⟨v,e,s⟩
    obtain ⟨a,b,hv⟩ := (D.ch.commute_iff' hd).mp
      (show Commute δ.val v.val from congrArg Units.val e)
    have hp : 0 < (matrix ℚ).det (a • 1 + b • γ.val.val) := by
      rw [det,← hv]; exact D.nrd_pos v
    have ht := ((matrix ℚ).isUnit_iff _).mpr (isUnit_iff_ne_zero.mpr hp.ne')
    exact ⟨⟨ht.unit,hp⟩, Subtype.ext (Units.ext (((matrix ℚ).commute_iff' hne).mpr ⟨a,b,rfl⟩)),
      (h _ _ _ _ rfl hv).mpr s⟩

theorem intertwine_aff {γ t : GLQr} {δ v : D.Aˣ} {a b : ℚ}
    (ht : t.val.val = a • 1 + b • γ.val.val)
    (hv : v.val = a • 1 + b • δ.val)
    {u} (hu : pr S (ad γ) * u = u * D.away δ) :
    pr S (ad t) * u = u * D.away v := by
  apply away_ext
  intro q h
  apply_fun ev S q at hu
  rw [map_mul,map_mul,ev_pr _ q h,ev_away D _ q h] at hu ⊢
  apply_fun Units.val at hu
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,loc_ad_val,D.splitU_val] at hu ⊢
  rw [ht,hv]
  simp only [map_add,map_smul,map_one,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hu,
    one_mul,mul_one]

/-! ## Putting the slots together -/

private theorem shift {x x' y y' t v u : G}
    (h : x = u*y) (h' : x' = u*y') (e : t*u = u*v) :
    x⁻¹*t*x' = y⁻¹*v*y' := by
  rw [h,h', ← mul_assoc, mul_assoc _ t u, e]; group

theorem Data.compare (T : Data S) [QA.HilbertTheory] :
    Nonempty (Fix Y (levG T.J T.K) T.f (levG T.L T.K) ≃
      Bool × Fix (Z T.D.Γ) (levD T.J T.H) (T.a,T.d) (levD T.L T.H)) := by
  apply T.definite.compare T.modular
  intro s i
  let γ := i.gamma s
  let δ := T.delta i
  have he : cpG γ = T.D.ch.cp δ.val :=
    (i.cp_gamma s).trans (T.cp_delta i).symm
  have hn : disc (cpG γ) ≠ 0 := (i.cp_gamma s).symm ▸ i.neg.ne
  obtain ⟨u,hu⟩ := away_bridge T.D γ δ hn he
  have hr (q : S) :
      LinkedSlots (loc q (ad γ)) (T.g q) (T.K q)
        (T.D.ramU q q.property δ) (T.d q) (T.H q) := by
    have hcp : (matrix _).cp (loc q (ad γ)).val = (Dq.ch q).cp (T.D.ramU q q.property δ).val := by
      rw [loc_ad_cp,T.D.ramU_val,T.D.ram_cp,he]
    exact (T.matched q).slots _ _ (congrArg Prod.fst hcp) (congrArg Prod.snd hcp)
  choose r left right equiv using hr
  let AwayOK := InSlot (T.D.away δ) T.a T.L
  have move {x y} (h : x = u*y) :
      InSlot (pr S (ad γ)) T.a T.L x ↔ AwayOK y := by
    rw [InSlot,shift h h hu]; rfl
  refine ⟨fun x y => pr S x = u*y.1 ∧ AwayOK y.1 ∧ ∀ q : S, r q (loc q x) (y.2 q), ?_,?_,?_⟩
  · intro x
    refine (T.slotG (γ := γ)).trans ⟨?_, ?_⟩
    · rintro ⟨ha,hl⟩
      choose y hy using fun q => (left ..).mp (hl q)
      have h := (mul_inv_cancel_left u (pr S x)).symm
      exact ⟨(_,y), h, (move h).mp ha,hy⟩
    · rintro ⟨y,h,ha,hl⟩
      exact ⟨(move h).mpr ha, fun q => (left ..).mpr ⟨_,hl q⟩⟩
  · intro y
    refine (T.slotD (δ := δ)).trans ⟨?_, ?_⟩
    · rintro ⟨ha,hl⟩
      choose x hx using fun q => (right ..).mp (hl q)
      exact ⟨_, (combine _ x).1, ha, fun q => by rw [(combine _ x).2]; exact hx q⟩
    · rintro ⟨x,-,ha,hl⟩
      exact ⟨ha, fun q => (right ..).mpr ⟨_,hl q⟩⟩
  · rintro x y x' y' ⟨hx,-,hl⟩ ⟨hx',-,hl'⟩
    refine exists_central_iff T.D γ δ hn he
      (fun t => x⁻¹ * ad t * x' ∈ levG T.J T.K)
      (fun v => y⁻¹ * T.D.diag v * y' ∈ levD T.J T.H) ?_
    intro a b t v ht hv
    simp only [memG,memD,map_mul,map_inv,Prod.fst_mul,Prod.fst_inv,Prod.snd_mul,Prod.snd_inv,
      Pi.mul_apply, Pi.inv_apply,T.D.diag_fst,T.D.diag_snd]
    rw [shift hx hx' (intertwine_aff T.D ht hv hu)]
    refine and_congr Iff.rfl (forall_congr' (fun q => ?_))
    apply equiv q _ _ _ _ (hl q) (hl' q) (algebraMap ℚ _ a) (algebraMap ℚ _ b)
    · rw [loc_ad_val,loc_ad_val,ht,map_add,map_smul,map_smul,map_one,
        algebraMap_smul,algebraMap_smul]
    · rw [T.D.ramU_val,T.D.ramU_val,hv,map_add,map_smul,map_smul,map_one,
        algebraMap_smul,algebraMap_smul]

theorem Global.assemblyStep [QA.HilbertTheory] : Global := by
  intro S h D a L J hl hc g K d H m n n'
  exact Data.compare ⟨h,D,a,L,J,hl,hc,g,K,d,H,m,n,n'⟩

end Match
end JL
end OAI.NumberTheory.Transcendence.Modularity
