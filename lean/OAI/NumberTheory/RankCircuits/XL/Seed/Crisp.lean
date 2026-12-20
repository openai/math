module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Pulse
public import OAI.NumberTheory.RankCircuits.XL.Seed.Vane

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function
open scoped Matrix

variable {p : Nat.Primes} {G : Type} [Group G]
local notation "k" => ZMod p

namespace Spy
variable (S : Spy p G)

/-- Regular elements used for prime selection. -/
structure Crisp (S : Spy p G) (g : G) : Prop where
  det : dm (S.R g) = 1
  reg : (S.R g).val.trace^2 ≠ 4
  cop : Nat.Coprime (orderOf g) p

lemma Crisp.conj {S : Spy p G} {g} (h : S.Crisp g) (t : G) :
    S.Crisp (t * g * t⁻¹) where
  det := by simp [h.det]
  reg := by
    rw [map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul,Matrix.trace_units_conj]
    exact h.reg
  cop := by
    change Nat.Coprime (orderOf ((MulAut.conj t) g)) _
    rw [MulEquiv.orderOf_eq]
    exact h.cop

variable {A : Type} [AddCommGroup A]

def Dimmed [Finite G] (r : Dance G A) :=
  ∀ g, S.Crisp g → ∀ t x, r.sweep (.zpowers g) (r t x) = r.sweep (.zpowers g) x

include S in
lemma four_ne : (4:k) ≠ 0 :=
  (show (4:k) = 2*2 by ring) ▸ mul_ne_zero S.two S.two

lemma crisp_small [Finite G] (cop : Nat.Coprime (Nat.card G) p)
    (f : sl p →+ A)
    (h : ∀ g, S.Crisp g → f (pr (S.R g).val) = 0) :
    ∀ x, f x = 0 := by
  intro x
  obtain ⟨y,rfl⟩ := S.pr_onto x
  refine S.reach (fun y ↦ f (pr y) = 0) (by simp)
    (fun _ _ a b ↦ by rw [map_add,map_add,a,b,add_zero]) (fun g d ↦ ?_) y
  have cg := cop.of_dvd_left (orderOf_dvd_natCard g)
  by_cases bad : (S.R g).val.trace^2 = 4
  · rw [S.repeated d cg bad,map_zero]
  · exact h g ⟨d,bad,cg⟩

lemma exists_small [Finite G] (cop : Nat.Coprime (Nat.card G) p) :
    ∃ g, S.Crisp g := by
  by_contra! n
  have h := S.crisp_small cop (.id _) (fun g hg ↦ (n g hg).elim) (hi p)
  exact one_ne_zero (α := k) (congrArg (fun x ↦ x.val 0 1) h)

lemma Dimmed.swept [Finite G] {S : Spy p G} {r : Dance G A}
    (h : S.Dimmed r) {f} (u : S.beat.Sync r f) (x) (g) (c : S.Crisp g) :
    r.sweep (.zpowers g) (f x) = 0 :=
  S.coin ((r.sweep _).comp f) (fun t x ↦ by
    rw [AddMonoidHom.comp_apply,u,h g c]
    rfl) x

lemma Crisp.unswept [Finite G] {S : Spy p G} {g : G} (c : S.Crisp g)
    {r : Dance G A} {x : A} (pale : Pale p A)
    (fix : r g x = x) (nil : r.sweep (.zpowers g) x = 0) :
    x = 0 := by
  have z : x ∈ r.fixed (.zpowers g) := by
    rw [Dance.fixed_powers,AddMonoidHom.mem_ker,Dance.delta_apply,fix,sub_self]
  rw [r.sweep_card _ z,Nat.card_zpowers] at nil
  exact Dance.cop_mem (U := ⊥) c.cop nil (pale.kills x)

lemma dim_small [Finite G] (cop : Nat.Coprime (Nat.card G) p) (pale : Pale p A)
    {r : Dance G A} (h : S.Dimmed r) {f} (u : S.beat.Sync r f) :
    ∀ x, f x = 0 :=
  S.crisp_small cop f (fun g c ↦ c.unswept pale
    (by rw [← u,S.pr_fixed c.det]) (h.swept u _ g c))

namespace Broad
variable (F : Broad p G)

def duskG : G := F.lift (-1)

lemma dark : ∀ x, F.beat F.duskG x = x := by
  intro x
  rw [beat_do,duskG,F.peek]
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower,slAdj_val,dm_val]
  simp [Matrix.det_neg]

structure Dart (F : Broad p G) (g : G) : Prop extends Crisp F.toSpy g where
  sq : g * g = F.duskG

lemma dart (x : Gl p) (d : x.val.det = 1) (h : x.val.trace = 0) :
    Dart F (F.lift x) := by
  rw [Matrix.trace_fin_two,← eq_neg_iff_add_eq_zero] at h
  have z : x*x = -1 := by
    rw [Matrix.det_fin_two,h] at d
    apply Units.ext
    rw [Units.val_mul,Units.val_neg,Units.val_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,h]
    · linear_combination -d
    · ring
    · ring
    · linear_combination -d
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [F.peek]; exact Units.ext d
  · rw [F.peek,Matrix.trace_fin_two,h,neg_add_cancel]
    simpa using F.four_ne.symm
  · refine F.cop.of_dvd_left (orderOf_dvd_of_pow_eq_one ?_)
    rw [← map_pow,show 4 = 2*2 from rfl,pow_mul,sq,sq,z]
    simp
  · rw [← map_mul,z]; rfl

lemma darts : ∃ i j, Dart F i ∧ Dart F j ∧ Dart F (i*j) := by
  have : ∃ a b : k, a*a+b*b = -1 := by
    rcases F.either with rfl | rfl
    · exact ⟨1,1,by decide⟩
    · exact ⟨2,0,by decide⟩
  obtain ⟨a,b,h⟩ := this
  let x : Mat k := !![0,1;-1,0]
  let y : Mat k := !![a,b;b,-a]
  have dx : x.det = 1 := by simp [x,Matrix.det_fin_two]
  have dy : y.det = 1 := by
    simp [y,Matrix.det_fin_two]
    linear_combination -h
  let i : Gl p := Matrix.GeneralLinearGroup.mkOfDetNeZero x (dx.symm ▸ one_ne_zero)
  let j : Gl p := Matrix.GeneralLinearGroup.mkOfDetNeZero y (dy.symm ▸ one_ne_zero)
  refine ⟨_,_,F.dart i dx ?_,F.dart j dy ?_,?_⟩
  · change x.trace = _
    simp [x,Matrix.trace_fin_two]
  · change y.trace = _
    simp [y,Matrix.trace_fin_two]
  · rw [← map_mul]
    apply F.dart
    · change (x*y).det = _
      rw [Matrix.det_mul,dx,dy,one_mul]
    · change (x*y).trace = _
      simp [x,y,Matrix.trace_fin_two]

lemma detect [Finite G] (pale : Pale p A)
    {r : Dance G A} (x : A) (dark : r F.duskG x = x)
    (nil : ∀ g, F.toSpy.Crisp g → r.sweep (.zpowers g) x = 0) :
    x = 0 := by
  have minus (g) (d : F.Dart g) : r g x = -x := by
    rw [eq_neg_iff_add_eq_zero]
    apply d.toCrisp.unswept (r := r) pale
    · rw [map_add,← r.mul,d.sq,dark,add_comm]
    · rw [map_add,r.sweep_act _ (Subgroup.mem_zpowers _),nil g d.toCrisp,add_zero]
  obtain ⟨i,j,hi,hj,hij⟩ := F.darts
  apply hij.toCrisp.unswept (r := r) pale _ (nil _ hij.toCrisp)
  rw [r.mul,minus j hj,map_neg,minus i hi,neg_neg]

lemma dim [Finite G] (pale : Pale p A)
    {r : Dance G A} (h : F.toSpy.Dimmed r) {f} (u : F.beat.Sync r f) (x) :
    f x = 0 := F.detect pale _ (by rw [← u,F.dark]) (h.swept u x)

lemma minus_eq (hp : (p:ℕ) = 5) : (2:k) * 2 = -1 := by
  have e : p = ⟨5,by decide⟩ := Subtype.ext hp
  subst p
  decide

lemma five_dark (hp : (p:ℕ) = 5) :
    F.fan.eye.z * F.fan.eye.z = F.duskG := by
  change F.lift (rob F.pair) * F.lift (rob F.pair) = F.lift (-1)
  rw [← map_mul,← map_mul]
  congr 1
  exact Units.ext (by
    rw [rob_val,Units.val_mul,F.pair_val,minus_eq hp,neg_smul,one_smul]
    rfl)

lemma five_off (hp : (p:ℕ) = 5) [Finite G] (pale : Pale p A)
    {r : Dance G A} (h : F.toSpy.Dimmed r) (x : A) :
    F.fan.eye.blot r x = 0 := by
  apply F.detect pale (r := r)
  · have e := (F.fan.eye.dusk_mem _).mp (F.fan.eye.blot_dusk (r := r) x)
    rw [← F.five_dark hp,r.mul,e,map_neg,e,neg_neg]
  · intro g c
    rw [Eye.blot_apply,map_sub,h g c,sub_self]

lemma five_sign (hp : (p:ℕ) = 5) (x) :
    F.beat F.fan.eye.z x = -x := by
  rw [beat_do]
  have rz : F.R F.fan.eye.z = rob F.pair := F.peek _
  apply Subtype.ext
  rw [rz,Submodule.coe_smul_of_tower,slAdj_val]
  have c : (rob F.pair).val * x.val = x.val * (rob F.pair).val :=
    Algebra.commutes _ _
  rw [c,mul_assoc,Units.mul_inv,mul_one,dm_val,rob_val,
    Matrix.det_smul,Matrix.det_one,mul_one,F.pair_val,Fintype.card_fin,sq,minus_eq hp,
    neg_smul,one_smul]; rfl

end Broad

lemma exists_crisp [Finite G] : ∃ g, S.Crisp g := by
  by_cases d : (p:ℕ) ∣ Nat.card G
  · obtain ⟨i,_,hi,_⟩ := (Broad.mk S (S.full d)).darts
    exact ⟨i,hi.toCrisp⟩
  exact S.exists_small (p.2.coprime_iff_not_dvd.mpr d).symm

lemma Dimmed.zero [Finite G] {S : Spy p G}
    {r : Dance G A} (h : S.Dimmed r) (pale : Pale p A)
    {f} (u : S.beat.Sync r f) (x) : f x = 0 := by
  by_cases d : (p:ℕ) ∣ Nat.card G
  · exact (Broad.mk S (S.full d)).dim pale h u x
  exact S.dim_small (p.2.coprime_iff_not_dvd.mpr d).symm pale h u x

namespace Broad
variable (F : Broad p G)

lemma three_airy [Finite G] (hp : (p:ℕ) = 3) : F.beat.Airy F.fan.Q := by
  let Q := F.fan.Q
  let f : sl p →+ k :=
    { toFun := fun x ↦ x.val 0 1
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have fixed (x : sl p) (h : x ∈ F.beat.fixed Q) (z : f x = 0) : x = 0 := by
    have hu := F.beat_mul (g := F.lift (up 1)) (by rw [F.peek,dm_up]) x
    rw [h _ (F.wing_mem 1),F.peek] at hu
    have e := Matrix.ext_iff.mpr hu 0 0
    have d := Matrix.ext_iff.mpr hu 0 1
    rw [Matrix.mul_apply, Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two] at e d
    simp [up_val] at e d
    have tr := sl_trace x
    rw [Matrix.trace_fin_two] at tr
    change x.val 0 1 = 0 at z
    rw [z,zero_add,add_zero] at d
    rw [d,← two_mul] at tr
    have r := (mul_eq_zero.mp tr).resolve_left F.two
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [d,r,z,e]
  let b := F.beat.breeze Q f
  let mv : Move Q Q := ⟨fun g x ↦ x * g⁻¹,by simp,by simp [mul_assoc]⟩
  have u : (F.beat.pre Q.subtype).Sync (mv.row k) b := fun g x ↦ funext fun j ↦ by
    change f (F.beat j (F.beat g x)) = f (F.beat (j * g⁻¹⁻¹ : Q) x)
    rw [inv_inv,Q.coe_mul,Dance.mul]
  have inj : Injective b := u.mono F.fan.ord (pale_sl p) fun x h z ↦
    fixed x (fun g hg ↦ h ⟨g,hg⟩ True.intro) (by
      have := congrFun z 1
      rwa [Dance.breeze_apply,Q.coe_one,Dance.one] at this)
  have surj := (inj.bijective_of_nat_card_le
    (by rw [Nat.card_fun,show Nat.card Q = p from F.fan.ord,
      Nat.card_eq_fintype_card,ZMod.card,card_sl,hp])).surjective
  intro x hx
  obtain ⟨y,hy⟩ := surj (fun g ↦ if g = 1 then f x else 0)
  refine ⟨y,?_⟩
  rw [← sub_eq_zero]
  let _ := Fintype.ofFinite Q
  apply fixed _ (sub_mem (F.beat.sweep_fixed Q y) hx)
  rw [map_sub,sub_eq_zero,Dance.sweep_apply,map_sum]
  change ∑ g : Q, b y g = f x
  rw [hy]; simp
