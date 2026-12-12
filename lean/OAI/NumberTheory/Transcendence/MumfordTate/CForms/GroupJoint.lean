module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupGround
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.Plane
public import OAI.NumberTheory.Transcendence.Groups.Group.Regular
public import OAI.NumberTheory.Transcendence.Groups.Group.Rational
import OAI.NumberTheory.Transcendence.MumfordTate.G.EtStable
import OAI.NumberTheory.Transcendence.Groups.RSys.ISum
import OAI.NumberTheory.Transcendence.Groups.BotTwist

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms

open Groups MixedTate.Modular.Weight Matrix Arith.Local Filter
open scoped ComplexConjugate


open Function (Injective)

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- Joint source, satisfying G and with regular h. -/
structure Joint where
  idx : FI
  X : Sys ⊥ idx
  cmp : X.Comparison
  regular : Regular (fun t => X.T (.hod t))

namespace Joint

variable (J : Joint)

/-- Our group. -/
abbrev G := J.X.group

/-- Galois homomorphisms. -/
def rho (ℓ : Nat.Primes) : (GK ⊥) →* J.G :=
  (J.cmp.etale.rhoHom ℓ).codRestrict _ (J.X.rho_mem_group ℓ)

/-- Jumps. -/
def j (σ : GalC) : J.G := ⟨_, J.X.jump_mem_group (σ := σ) (by exact Fixes.bot σ)⟩

/-- The complex conjugation element. -/
abbrev c := J.j kappa

-- Explicit marking also avoids unnecessary code generation.
noncomputable def h (t : HT) : J.G := ⟨_, J.X.T_mem_group (.hod t)⟩

/-- Twisted Hodge generators. -/
def th (σ : GalC) (t : HT) : J.G :=
  ⟨_, J.X.definedOver_group σ (.rat _) (J.h t).property⟩

theorem rho_val (ℓ σ) : (J.rho ℓ σ).val = J.X.rho ℓ σ := rfl
theorem th_val (σ t) : (J.th σ t).val = twist σ (J.X.T (.hod t)) := rfl
theorem th_one (t) : J.th 1 t = J.h t := Subtype.ext (by rw [th_val]; ext; rfl)

theorem regular_h : Regular J.h := J.regular.subtype_mk _

theorem h_one : J.h 1 = 1 := by
  obtain ⟨M,hM⟩ := J.cmp.mhs
  exact Subtype.ext ((hM.act _).trans (map_one _))

end Joint

/-- Eventually, for every geometric Frobenius element at p. -/
def ForFrob (P : Nat.Primes → (GK ⊥) → Prop) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ (i : qbar →+* PadicAlgCl p) (σ : GK ⊥),
    IsGeoFrobK ⊥ i σ → P p σ

structure Rep (J : Joint) (n : Type) [DecidableEq n] [Fintype n] where
  a : J.G →* Matrix n n ℂ
  reg : Regular a

variable {J : Joint} {n : Type} [DecidableEq n] [Fintype n]

/-- Agreement with comparison on algebraic subspace. -/
def HasFrame (R : Rep J n) (P : GL n ℂ) : Prop :=
  ∃ b d : Matrix J.idx n ℂ,
    IsRationalPoint qbar b ∧ IsRationalPoint qbar d ∧
    Injective b.mulVec ∧ J.X.P.val * b = d * P.val ∧
    (∀ g : J.G, g.val.val * b = b * R.a g)

structure TateRep (J : Joint) extends Rep J Unit where
  p : GL Unit ℂ
  period : p.val () () = tpi
  frame : HasFrame toRep p
  th (σ : GalC) (t : HT) : a (J.th σ t) () () = σ ((t.1.val * t.2.val)⁻¹)

structure External (J : Joint) (f : Form) (P : G2) extends Rep J (Fin 2) where
  frame : HasFrame toRep P
  frob : ∃ ℓ, ForFrob fun p σ => (a (J.rho ℓ σ)).trace = conj (f.a p)

/-- Packet plane in Hodge basis. -/
structure Pack (J : Joint) (f : Form) extends Rep J (Fin 2) where
  hod (t : HT) : a (J.h t) = diagonal ![t.1.val ^ f.w, t.2.val ^ f.w]
  swap : a J.c = !![0,1; 1,0]
  th (σ : GalC) (t : HT) : ∃ S : G2,
    a (J.th σ t) * S.val = S.val * diagonal ![σ (t.1.val ^ f.w), σ (t.2.val ^ f.w)] ∧
    (a (J.j σ) * S.val) 0 0 = 1 ∧ (a (J.j σ) * S.val) 1 0 = 0
  frob (ℓ : Nat.Primes) :
    ForFrob fun p σ =>
      (a (J.rho ℓ σ)).trace = conj (f.a p) ∧
      (a (J.rho ℓ σ)).det = (f.eps p.val)⁻¹ * (p.val : ℂ)^f.w

/-! ### Constructing all three representations by lifting -/

lemma Joint.exists_rep {b : Matrix J.idx n ℂ}
    (bi : Injective b.mulVec) (ℓ : Nat.Primes)
    (stable : ∀ σ, MatStable (J.X.rho ℓ σ).val b.mulVecLin.range) :
    ∃ R : Rep J n, ∀ g : J.G, g.val.val * b = b * R.a g := by
  have ex (g : J.G) := (RSys.matStable_etGroup stable
    (show g.val ∈ J.X.etGroup ℓ from (J.cmp.etGroup_eq ℓ).ge g.property)).lift_gl bi
  choose a ha using ex
  let r : J.G →* Matrix n n ℂ :=
    { toFun := fun g => (a g).val
      map_one' := mat_cancel_left bi ((ha _).trans (by simp))
      map_mul' := fun g h => mat_cancel_left bi ((ha _).trans (msq_mul (ha g) (ha h)).symm) }
  obtain ⟨d,hd⟩ := minj_iff_leftInverse.mp bi
  have reg : Regular r := by
    have e : r = fun g : J.G => d * (g.val.val * b) := by
      funext g; rw [← ha, ← Matrix.mul_assoc, hd, Matrix.one_mul]; rfl
    rw [e]
    exact regular_const.matrix_mul (regular_subtype_val.units_val.matrix_mul regular_const)
  exact ⟨⟨r, reg⟩, fun _ => (ha _).symm⟩

variable {i : Type} [DecidableEq i] [Fintype i] {X : Sys ⊥ i}

/-- Placing a smaller system into the joint one. -/
structure Inclusion (X : Sys ⊥ i) (J : Joint) where
  e : Matrix J.idx i ℂ
  hom : X.IsHom J.X e
  inj : Injective e.mulVec
  period : J.X.P.val * e = e * X.P.val

namespace Inclusion

variable (I : Inclusion X J)

/-- Agreement of operators. -/
def matchesOp (g : J.G) (s : GL i ℂ) : Prop := g.val.val * I.e = I.e * s.val

lemma rho (ℓ σ) : I.matchesOp (J.rho ℓ σ) (X.rho ℓ σ) :=
  (I.hom.rho_comm ..).symm

lemma hod (t : HT) : I.matchesOp (J.h t) (X.T (.hod t)) :=
  (I.hom.comm ..).symm

lemma jump (σ : GalC) : I.matchesOp (J.j σ) (X.jump σ) :=
  (I.hom.jump_comm (.bot _)).symm

lemma th (σ t) :
    I.matchesOp (J.th σ t) (twist σ (X.T (.hod t))) := by
  have h := congrArg (twist σ) (show _ = _ from I.hod t)
  rw [twist_matrix_mul, twist_matrix_mul, I.hom.rat σ (.rat _)] at h
  exact h

structure Lift (b : Matrix i n ℂ) (R : Rep J n) : Prop where
  inj : Injective b.mulVec
  comm (g : J.G) : g.val.val * (I.e * b) = (I.e * b) * R.a g

variable {b : Matrix i n ℂ}

lemma exists_lift (bi : Injective b.mulVec) (ℓ : Nat.Primes)
    (stable : ∀ σ, ∃ s : Matrix n n ℂ, (X.rho ℓ σ).val * b = b * s) :
    ∃ R, I.Lift b R := by
  obtain ⟨R,hR⟩ := Joint.exists_rep (J := J) (minj_mul I.inj bi) ℓ fun σ => by
    obtain ⟨_,hs⟩ := stable σ
    exact matStable_range (msq_mul (I.rho ℓ σ) hs).symm
  exact ⟨R, bi, hR⟩

variable {I} {R : Rep J n}

lemma Lift.frame (h : I.Lift b R)
    {P : GL n ℂ} {d : Matrix i n ℂ}
    (br : IsRationalPoint qbar b) (dr : IsRationalPoint qbar d)
    (he : X.P.val * b = d * P.val) : HasFrame R P := by
  have er := I.hom.rat.mono qbar
  exact ⟨_, _, er.mat_mul br, er.mat_mul dr, minj_mul I.inj h.inj, msq_mul I.period he, h.comm⟩

lemma Lift.action (h : I.Lift b R) {g : J.G} {s}
    (e : I.matchesOp g s) : s.val * b = b * R.a g := by
  apply mat_cancel_left I.inj
  unfold matchesOp at e
  rw [← Matrix.mul_assoc, ← e, Matrix.mul_assoc, h.comm, Matrix.mul_assoc]

lemma Lift.eq (h : I.Lift b R) {g : J.G} {s} {a}
    (e : I.matchesOp g s) (he : s.val * b = b * a) : R.a g = a :=
  mat_cancel_left h.inj ((h.action e).symm.trans he)

end Inclusion

lemma Inclusion.exists_tate {t : Sys ⊥ Unit} (I : Inclusion t J)
    (act : t.TateAction RI.hod) (p : t.P.val () () = tpi) :
    Nonempty (TateRep J) := by
  obtain ⟨R,h⟩ := I.exists_lift (b := 1) minj_one
    ⟨2, Nat.prime_two⟩ (fun _ => ⟨_, (Matrix.mul_one _).trans (Matrix.one_mul _).symm⟩)
  refine ⟨⟨R, t.P, p, h.frame (d := 1) ?_ ?_ (by simp), fun σ u => ?_⟩⟩
  · exact isRationalPoint_one
  · exact isRationalPoint_one
  rw [h.eq (I.th ..) ((Matrix.mul_one _).trans (Matrix.one_mul _).symm)]
  rw [← Units.val_mul, ← Units.val_inv_eq_inv_val]
  exact congrArg (fun z : ℂˣ => σ z.val) (act u)

variable {geo : GeoPred} {f : Form}

lemma IndexedPeriod.support {P : G2} (hP : IndexedPeriod geo true f P) :
    ∃ (i : FI) (X : Sys ⊥ i), geo ⊥ X ∧
      ∀ (J : Joint), Inclusion X J → Nonempty (External J f P) := by
  obtain ⟨i,X,b,d,ℓ,ρ,hX,br,dr,bi,e,comm,tr⟩ := hP
  refine ⟨_, X, hX, fun J I => ?_⟩
  obtain ⟨R,h⟩ := I.exists_lift bi ℓ (fun _ => ⟨_, comm _⟩)
  refine ⟨⟨R, h.frame br dr e, ℓ, ?_⟩⟩
  unfold ForFrob
  filter_upwards [tr] with p hp ω σ hf
  rw [h.eq (I.rho ..) (comm _)]
  exact hp ω σ hf

/-! ### Packet lifting -/

variable {M : ℕ}

lemma Packet.frob_coord [Theory] (A : Packet X f.n M)
    (level : f.level ∣ M) (full : A.Full) (tr : A.EtaleTraces)
    {b} (basis : PlaneBasis (A.plane f.form) b) (ℓ : Nat.Primes) :
    ForFrob fun p σ =>
      (coord b (X.rho ℓ σ)).val.trace = conj (f.a p) ∧
      (coord b (X.rho ℓ σ)).val.det = (f.eps p.val)⁻¹ * (p.val : ℂ)^f.w := by
  unfold ForFrob
  have ht := tr f.form level
  unfold Traces at ht
  filter_upwards [ht, eventually_cofinite_ne ℓ, f.good_conj] with p ht ne c ω σ hf
  rw [c]
  have hs := full.stable f.form level (X.rho_mem_group ℓ σ)
  exact ht ℓ ne.symm ω σ hf b basis _ (basis.comm hs)

lemma PacketExpression.indexed [Theory] {k : ℕ} {g : Newform k} {P : G2}
    (h : PacketExpression geo g P) : IndexedPeriod geo true ⟨k,g⟩ P := by
  obtain ⟨M,i,X,A,hX,level,full,tr,b,d,br,dr,basis,e⟩ := h
  let ℓ : Nat.Primes := ⟨2,Nat.prime_two⟩
  refine ⟨i,X,b,d,ℓ,fun σ => coord b (X.rho ℓ σ),hX,br,dr,basis.inj,e,
    fun σ => basis.comm (full.stable g level (X.rho_mem_group ℓ σ)), ?_⟩
  have ht := A.frob_coord (f := ⟨k,g⟩) level full tr basis ℓ
  unfold ForFrob at ht
  filter_upwards [ht] with p hp ω σ hf
  exact (hp ω σ hf).1

private lemma twist_diag (σ : GalC) (a b : ℂ) :
    twist σ (diagonal ![a,b]) = diagonal ![σ a, σ b] := by
  ext i j
  change σ (diagonal _ i j) = _
  fin_cases i <;> fin_cases j <;> simp

lemma Inclusion.Lift.pack_th [Theory] {I : Inclusion X J} {R : Rep J (Fin 2)}
    {A : Packet X f.n M} (level : f.level ∣ M)
    (h : I.Lift (A.pair f.form) R) (σ : GalC) (t : HT) :
    ∃ S : G2,
      R.a (J.th σ t) * S.val = S.val * diagonal ![σ (t.1.val ^ f.w), σ (t.2.val ^ f.w)] ∧
      (R.a (J.j σ) * S.val) 0 0 = 1 ∧ (R.a (J.j σ) * S.val) 1 0 = 0 := by
  let g := f.form.gal (galCEqv σ)⁻¹
  have hg : g.level ∣ M := by simpa [g, Theory.gal_level] using level
  have e : g.gal (galCEqv σ) = f.form := by
    rw [← f.form.gal_mul, mul_inv_cancel, f.form.gal_one]
  have bg := A.pair_basis g hg
  have tw := bg.twists σ
  rw [A.twist_plane g hg, e] at tw
  obtain ⟨S,hS⟩ := (A.pair_basis _ level).change tw
  refine ⟨S, ?_, ?_⟩
  · apply mat_cancel_left h.inj
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc _ S.val, ← h.action (I.th σ t),
      Matrix.mul_assoc, hS]
    have eqn := congrArg (twist σ) (bg.comm (A.hod_stable g hg t))
    rw [A.coord_hod g hg, twist_matrix_mul, twist_matrix_mul, twist_diag] at eqn
    exact eqn
  · suffices (R.a (J.j σ) * S.val).col 0 = Pi.single 0 1 from
      ⟨congrFun this 0, congrFun this 1⟩
    apply h.inj
    rw [Matrix.mulVec_single_one]
    change (A.pair f.form * (R.a (J.j σ) * S.val)).col 0 = _
    rw [← Matrix.mul_assoc, ← h.action (I.jump _), Matrix.mul_assoc, hS]
    change (X.jump σ).val *ᵥ twist σ (A.hol g) = A.hol f.form
    rw [A.jump g hg, e]

lemma Inclusion.exists_pack [Theory] (I : Inclusion X J)
    {A : Packet X f.n M} (level : f.level ∣ M)
    (full : A.Full) (tr : A.EtaleTraces) : Nonempty (Pack J f) := by
  have basis := A.pair_basis _ level
  have comm (ℓ σ) := basis.comm (full.stable _ level (X.rho_mem_group ℓ σ))
  obtain ⟨R,h⟩ := I.exists_lift basis.inj ⟨2,Nat.prime_two⟩ (fun σ => ⟨_, comm _ σ⟩)
  refine ⟨⟨R, fun t => ?_, ?_, h.pack_th level, fun ℓ => ?_⟩⟩
  · rw [h.eq (I.hod t) (basis.comm (A.hod_stable _ level t))]
    exact A.coord_hod _ level t
  · exact (h.eq (I.jump kappa) (basis.comm (A.c_stable _))).trans (A.coord_c _ level)
  · have ht := A.frob_coord level full tr basis ℓ
    unfold ForFrob at *
    filter_upwards [ht] with p hp ω σ hf
    rw [h.eq (I.rho ..) (comm ..)]
    exact hp ω σ hf

/-! ### Common source by direct sum -/

def RegularAction : Prop :=
  ∀ {i : Type} [DecidableEq i] [Fintype i] (M : MHS i), Regular M.action

variable {ι : Type} {t : Sys ⊥ Unit}

def Supportable (geo : GeoPred) (R : Joint → Prop) : Prop :=
  ∃ (i : FI) (X : Sys ⊥ i), geo ⊥ X ∧
      ∀ (J : Joint), Inclusion X J → R J

theorem Inputs.simultaneous [Finite ι] (hh : Inputs geo t) (reg : RegularAction)
    (R : ι → Joint → Prop) (hs : ∀ k, Supportable geo (R k)) : ∃ J, ∀ k, R k J := by
  classical
  have := Fintype.ofFinite ι
  simp only [Supportable] at hs
  choose i X hX hR using hs
  let Y := RSys.iSum X
  have cmp : Y.Comparison := hh.comparison Y ((hh.basic.tens _).iSum hX)
  have hr : Regular (fun t => Y.T (.hod t)) := by
    obtain ⟨M,hM⟩ := cmp.mhs
    exact (reg M).congr fun t => (hM.act t).symm
  refine ⟨⟨.of _, Y, cmp, hr⟩, fun k => hR _ _ ?_⟩
  refine ⟨_, RSys.isHom_blockIn X k, minj_blockIn .., ?_⟩
  exact ((RSys.dR_eq_iff ..).mp (RSys.dR_blockIn X k)).symm

/-- Remaining calculation on a common source. -/
def JointAnalysis : Prop :=
  ∀ (J : Joint) (_ : TateRep J)
    {ι : Type} [Finite ι] (F : ι → Form) (P : ι → G2)
    (_ : ∀ i, Pack J (F i)) (_ : ∀ i, External J (F i) (P i)), Analysis F P

theorem groupBridge [Theory] (one : LevelOneTwist) (reg : RegularAction)
    (h : JointAnalysis) : GroupBridge where
  indexed := PacketExpression.indexed
  claims hh := Analyzed.claims (by
    constructor
    · intro f
      obtain ⟨_,hp⟩ := hh.packets _ f.form
      exact ⟨_, hp.indexed⟩
    · intro ι _ F P hp
      let R : Option (ι ⊕ ι) → Joint → Prop
        | none, J => Nonempty (TateRep J)
        | some (.inl k), J => Nonempty (Pack J (F k))
        | some (.inr k), J => Nonempty (External J (F k) (P k))
      obtain ⟨J,hR⟩ := hh.simultaneous reg R (by
        rintro (_|k|k)
        · exact ⟨.of Unit, _, hh.basic.tate, fun _ I => I.exists_tate hh.basic.tateAction hh.tate⟩
        · obtain ⟨_,_,_,_,_,hg,l,f,t,_⟩ := hh.packets _ (F k).form
          exact ⟨_,_,hg, fun _ I => I.exists_pack l f t⟩
        · exact (hp k).support)
      exact h J (Classical.choice (hR none)) F P
        (fun k => Classical.choice (hR (some (.inl k))))
        (fun k => Classical.choice (hR (some (.inr k))))) one

/-! ### The identity component -/

namespace Joint

variable (J : Joint)

/-- Identity component inside G. -/
def MT : Subgroup J.G := (zIdentityComponent J.G).subgroupOf J.G

lemma mem_MT {g : J.G} : g ∈ J.MT ↔ g.val ∈ J.X.mt RI.hod := by
  rw [J.cmp.mt_eq]; rfl

lemma th_mem (σ t) : J.th σ t ∈ J.MT :=
  J.mem_MT.mpr (J.X.definedOver_mt _ σ (.rat _) (J.X.T_mem_mt _ t))

lemma MT_open : ZOpen (J.MT : Set J.G) := zOpen_zIdentityComponent _

lemma j_rho (ℓ σ) : (J.j σ)⁻¹ * J.rho ℓ (resBot σ) ∈ J.MT :=
  J.cmp.jump_component _ (.bot _)

lemma MT_closed : ZClosed (J.MT : Set J.G) :=
  J.X.zClosed_group.zIdentityComponent.subgroupOf _

lemma MT_le {S : Subgroup J.G} (cl : ZClosed (S : Set J.G)) (gen : ∀ σ t, J.th σ t ∈ S) :
    J.MT ≤ S := by
  have sub : J.X.mt RI.hod ≤ S.map J.G.subtype := by
    have h : J.X.mt RI.hod ≤ zSubgroupClosureOver ℚ (Set.range (J.X.T ∘ RI.hod)) :=
      J.X.mt_minimal _ (zClosed_zSubgroupClosureOver ..) (definedOver_zSubgroupClosureOver _ _)
        (fun t => subset_zSubgroupClosureOver _ _ ⟨t,rfl⟩)
    apply h.trans
    rw [zSubgroupClosureOver_eq_iUnion]
    refine zSubgroupClosure_minimal ?_ (J.X.zClosed_group.map_subtype cl)
    refine Set.iUnion₂_subset fun σ _ => ?_
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨J.th σ t, gen σ t, rfl⟩
  intro g hg
  obtain ⟨x,hx,e⟩ := sub (J.mem_MT.mp hg)
  exact (Subtype.ext e : x = g) ▸ hx

structure Character (A : J.G → ℂ) : Prop where
  reg : Regular A
  one : A 1 = 1
  mul {g h} (hg : g ∈ J.MT) (hh : h ∈ J.MT) : A (g*h) = A g * A h

namespace Character
variable {J} {A B : J.G → ℂ}

lemma pow (ha : J.Character A) (n : ℕ) : J.Character (fun g => A g ^ n) where
  reg := ha.reg.pow _
  one := by rw [ha.one, one_pow]
  mul hg hh := by rw [ha.mul hg hh, mul_pow]

lemma inv (ha : J.Character A) {g} (hg : g ∈ J.MT) : A g⁻¹ = (A g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← ha.mul (J.MT.inv_mem hg) hg, inv_mul_cancel, ha.one])

lemma eq (ha : J.Character A) (hb : J.Character B)
    (gen : ∀ σ t, A (J.th σ t) = B (J.th σ t))
    {g} (hg : g ∈ J.MT) : A g = B g := by
  let S : Subgroup J.G :=
    { carrier := {g | g ∈ J.MT ∧ A g = B g}
      one_mem' := ⟨J.MT.one_mem, ha.one.trans hb.one.symm⟩
      mul_mem' := fun ⟨h,e⟩ ⟨h',e'⟩ =>
        ⟨J.MT.mul_mem h h', by rw [ha.mul h h', hb.mul h h', e,e']⟩
      inv_mem' := fun ⟨h,e⟩ => ⟨J.MT.inv_mem h, by rw [ha.inv h, hb.inv h, e]⟩ }
  have sub : J.MT ≤ S := J.MT_le
    (J.MT_closed.inter (ha.reg.zClosed_eq hb.reg))
    (fun _ _ => ⟨J.th_mem _ _, gen ..⟩)
  exact (sub hg).2

end Character
end Joint

/-! ### Determinants -/

namespace Rep

variable (R : Rep J n)

lemma inv_left (g : J.G) : R.a g⁻¹ * R.a g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
lemma inv_right (g : J.G) : R.a g * R.a g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

lemma det_ne (g : J.G) : (R.a g).det ≠ 0 :=
  left_ne_zero_of_mul (show (R.a g).det * (R.a g⁻¹).det ≠ 0 by rw [← det_mul, R.inv_right, det_one]; exact one_ne_zero)

lemma character_det : J.Character (fun g => (R.a g).det) where
  reg := R.reg.matrix_det
  one := by rw [map_one, det_one]
  mul _ _ := by rw [map_mul, det_mul]

end Rep

noncomputable def TateRep.chi (T : TateRep J) : J.G →* ℂ where
  toFun g := T.a g () ()
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul, mul_apply]; simp

lemma TateRep.reg_chi (T : TateRep J) : Regular T.chi :=
  T.reg.matrix_apply () ()

lemma Pack.th_det (R : Pack J f) (σ t) :
    (R.a (J.th σ t)).det = σ (t.1.val * t.2.val) ^ f.w := by
  obtain ⟨S,h,-⟩ := R.th σ t
  have e := congrArg det h
  rw [det_mul, det_mul, det_diagonal, Fin.prod_univ_two] at e
  apply mul_right_cancel₀ (show S.val.det ≠ 0 from S.det.ne_zero)
  rw [e, mul_comm, ← map_pow, mul_pow, map_mul]; rfl

lemma Pack.det_eq (R : Pack J f) (T : TateRep J) {g} (hg : g ∈ J.MT) :
    T.chi g ^ f.w * (R.a g).det = 1 := by
  have ha : J.Character (fun y => T.chi y ^ f.w * (R.a y).det) :=
    { reg := (T.reg_chi.pow _).mul R.reg.matrix_det
      one := by rw [map_one, map_one, det_one, one_pow, mul_one]
      mul := by intros; rw [map_mul, map_mul, mul_pow, det_mul, mul_mul_mul_comm] }
  have hb : J.Character (fun _ => 1) := ⟨regular_const, rfl, fun _ _ => (mul_one _).symm⟩
  refine ha.eq hb (fun σ t => ?_) hg
  rw [show T.chi (J.th σ t) = _ from T.th σ t, R.th_det, ← mul_pow, ← map_mul,
    inv_mul_cancel₀ (mul_ne_zero t.1.ne_zero t.2.ne_zero), map_one, one_pow]

/-! ### Monomial representations -/

/-- diagonal -/
def Diag (a : Mat) : Prop := a 0 1 = 0 ∧ a 1 0 = 0

/-- anti-diagonal -/
def Anti (a : Mat) : Prop := a 0 0 = 0 ∧ a 1 1 = 0

section
variable {a b : Mat}

lemma Anti.trace (h : Anti a) : a.trace = 0 := by rw [trace_fin_two, h.1, h.2, add_zero]

lemma Diag.not_anti (ha : Diag a) (h : a.det ≠ 0) (h' : Anti a) : False :=
  h (by rw [det_fin_two,h'.1,ha.1,zero_mul,zero_mul,sub_self])

lemma Diag.ne (ha : Diag a) (h : a.det ≠ 0) : a 0 0 ≠ 0 ∧ a 1 1 ≠ 0 := by
  rwa [det_fin_two,ha.1,zero_mul,sub_zero,mul_ne_zero_iff] at h

lemma Anti.ne (ha : Anti a) (h : a.det ≠ 0) : a 0 1 ≠ 0 ∧ a 1 0 ≠ 0 := by
  rwa [det_fin_two,ha.1,zero_mul,zero_sub,neg_ne_zero,mul_ne_zero_iff] at h

lemma Diag.one : Diag 1 := ⟨rfl,rfl⟩

lemma Diag.entry (ha : Diag a) (b : Mat) (j k : Fin 2) :
    (a*b) j k = a j j * b j k := by
  fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, ha.1, ha.2]

lemma Diag.mul (ha : Diag a) (hb : Diag b) : Diag (a*b) := by
  simp [Diag, ha.entry, hb.1, hb.2]

lemma Diag.mul_anti (ha : Diag a) (hb : Anti b) : Anti (a*b) := by
  simp [Anti, ha.entry, hb.1, hb.2]

lemma Anti.mul (ha : Anti a) (hb : Anti b) : Diag (a*b) := by
  simp [Diag, mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]

lemma Anti.mul_diag (ha : Anti a) (hb : Diag b) : Anti (a*b) := by
  simp [Anti, mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]

end

lemma Rep.closed_diag (R : Rep J (Fin 2)) : ZClosed {g | Diag (R.a g)} :=
  ((R.reg.matrix_apply 0 1).zClosed_eq regular_const).inter
    ((R.reg.matrix_apply 1 0).zClosed_eq regular_const)

lemma Rep.closed_anti (R : Rep J (Fin 2)) : ZClosed {g | Anti (R.a g)} :=
  ((R.reg.matrix_apply 0 0).zClosed_eq regular_const).inter
    ((R.reg.matrix_apply 1 1).zClosed_eq regular_const)

namespace Pack

variable (R : Pack J f)

def Mono : Prop :=
  ∀ g, Diag (R.a g) ∨ Anti (R.a g)

open Classical in
def sign (g : J.G) : ℂ := if Diag (R.a g) then 1 else -1

lemma diag_iff {g} : Diag (R.a g) ↔ R.sign g = 1 := by
  unfold sign
  split
  · exact iff_of_true (by assumption) rfl
  · exact iff_of_false (by assumption) (by norm_num)

lemma sign_anti {g} (h : Anti (R.a g)) : R.sign g = -1 :=
  ite_eq_right (fun d => d.not_anti (R.det_ne _) h)

lemma anti_c : Anti (R.a J.c) := by rw [R.swap]; exact ⟨rfl,rfl⟩

lemma sign_c : R.sign J.c = -1 := R.sign_anti R.anti_c

lemma sign_sq (g : J.G) : R.sign g ^ 2 = 1 := by unfold sign; split <;> norm_num

lemma diag_one : Diag (R.a 1) := by rw [map_one]; exact Diag.one

lemma sign_one : R.sign 1 = 1 := R.diag_iff.mp R.diag_one

namespace Mono
variable {R}

lemma sign_mul (m : R.Mono) (g g' : J.G) : R.sign (g*g') = R.sign g * R.sign g' := by
  rcases m g with d | d <;> rcases m g' with e | e
  · rw [R.diag_iff.mp d, R.diag_iff.mp e, mul_one, ← R.diag_iff, map_mul]; exact d.mul e
  · rw [R.diag_iff.mp d, R.sign_anti e, one_mul]
    apply R.sign_anti; rw [map_mul]; exact d.mul_anti e
  · rw [R.sign_anti d, R.diag_iff.mp e, mul_one]
    apply R.sign_anti; rw [map_mul]; exact d.mul_diag e
  · rw [R.sign_anti d, R.sign_anti e, neg_mul_neg, one_mul, ← R.diag_iff, map_mul]; exact d.mul e

lemma anti_iff (m : R.Mono) {g} : Anti (R.a g) ↔ ¬ Diag (R.a g) :=
  ⟨fun h d => d.not_anti (R.det_ne _) h, (m g).resolve_left⟩

lemma open_diag (m : R.Mono) : ZOpen {g | Diag (R.a g)} := by
  have e : {g | Diag (R.a g)} = {g | Anti (R.a g)}ᶜ :=
    Set.ext fun _ => (not_congr m.anti_iff |>.trans not_not).symm
  rw [e]
  exact R.closed_anti.isOpen_compl

lemma diag (m : R.Mono) {g} (hg : g ∈ J.MT) : Diag (R.a g) := by
  let := zariski J.G
  have con : IsConnected (J.MT : Set J.G) :=
    (zConnected_zIdentityComponent J.G).subgroupOf (zIdentityComponent_le _)
  have cl : IsClopen {g | Diag (R.a g)} := ⟨R.closed_diag, m.open_diag⟩
  exact con.isPreconnected.subset_isClopen cl ⟨1, J.MT.one_mem, R.diag_one⟩ hg

lemma sign_j (m : R.Mono) (ℓ σ) :
    R.sign (J.j σ) = R.sign (J.rho ℓ (resBot σ)) := by
  have h := m.sign_mul (J.j σ) ((J.j σ)⁻¹ * J.rho ℓ (resBot σ))
  rw [mul_inv_cancel_left, R.diag_iff.mp (m.diag (J.j_rho ℓ σ)), mul_one] at h
  exact h.symm

lemma character (m : R.Mono) :
    J.Character (fun g => R.a g 0 0) where
  reg := R.reg.matrix_apply ..
  one := by rw [map_one]; rfl
  mul hg _ := by rw [map_mul, (m.diag hg).entry]

open Classical in
lemma th00 (m : R.Mono) (σ t) :
    R.a (J.th σ t) 0 0 =
      σ (if R.sign (J.j σ) = 1 then t.1.val else t.2.val) ^ f.w := by
  obtain ⟨S,h,d,e⟩ := R.th σ t
  have diag := m.diag (J.th_mem σ t)
  rw [← map_pow]
  split
  next hy =>
    have dj := R.diag_iff.mpr hy
    rw [dj.entry] at d
    have ne : S.val 0 0 ≠ 0 := right_ne_zero_of_mul (d ▸ one_ne_zero)
    have eq := congrArg (fun x : Mat => x 0 0) h
    rw [diag.entry, mul_diagonal, mul_comm (S.val _ _)] at eq
    exact mul_right_cancel₀ ne eq
  next hy =>
    have aj := m.anti_iff.mpr (mt R.diag_iff.mp hy)
    rw [mul_apply, Fin.sum_univ_two, aj.2, zero_mul, add_zero] at e
    have zero := (mul_eq_zero.mp e).resolve_left (aj.ne (R.det_ne _)).2
    have ne : S.val 0 1 ≠ 0 := by
      intro e
      have h : S.val.det ≠ 0 := S.det.ne_zero
      exact h (by rw [det_fin_two,zero,e,zero_mul,zero_mul,sub_self])
    have eq := congrArg (fun x : Mat => x 0 1) h
    rw [diag.entry, mul_diagonal, mul_comm (S.val _ _)] at eq
    exact mul_right_cancel₀ ne eq

/-- If two monomial planes have the same sign on jumps, then their first diagonal
characters match on MT up to weights. -/
lemma match00 {f' : Form} {R' : Pack J f'} (m : R.Mono) (m' : R'.Mono)
    (s : ∀ σ, R.sign (J.j σ) = R'.sign (J.j σ))
    {g} (hg : g ∈ J.MT) :
    (R.a g 0 0)^f'.w = (R'.a g 0 0)^f.w :=
  (m.character.pow _).eq (m'.character.pow _) (fun σ t => by
    rw [m.th00,m'.th00,s,← pow_mul,← pow_mul,mul_comm]) hg

end Mono
end Pack

end OAI.NumberTheory.Transcendence.MumfordTate.CForms
