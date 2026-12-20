module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Shutter

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Function Dance

variable {G : Type} [Group G]
variable {p : Nat.Primes} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {r : Dance G A} {s : Dance G B} {t : Dance G C}
variable {i : A →+ B} {j : B →+ C}

def fanStep {Q : Subgroup G} (w : G) : Option Q → G
  | none => 1
  | some q => q.val * w

structure Fan (p : Nat.Primes) (G : Type) [Group G] where
  eye : Eye p G
  Q : Subgroup G
  ord : Nat.card Q = p
  t : (ZMod p)ˣ →* G
  norm (u : (ZMod p)ˣ) (q) : q ∈ Q → (t u)⁻¹ * q * t u ∈ Q
  q : Q
  ne : q.val ≠ 1
  orbit (g) : g ∈ Q → g ≠ 1 → ∃! u, (t u)⁻¹ * q.val * t u = g
  B : Subgroup G
  tq : Q ≤ B
  tt (u) : t u ∈ B
  gen (H : Subgroup G) : Q ≤ H → (∀ u, t u ∈ H) → eye.z ∈ H → B ≤ H
  w : G
  cell (g : G) : ∃! j : Option Q, (fanStep w j)⁻¹ * g ∈ B

namespace Fan
variable (F : Fan p G)

abbrev tor (r : Dance G A) := r.pre F.t

def Sun (r : Dance G A) := ∀ x, r F.eye.z x = x

lemma light_sun (r : Dance G A) : F.Sun (F.eye.light r) := F.eye.bright

lemma in_B {x : A} (hs : F.Sun r) (hq : x ∈ r.fixed F.Q)
    (ht : x ∈ (F.tor r).still) : x ∈ r.fixed F.B :=
  fun _ h ↦ F.gen (r.stab x) (fun _ h ↦ hq _ h) (still_mem.mp ht) (hs x) h

lemma to_tor (r : Dance G A) : r.fixed F.B ≤ (F.tor r).still :=
  fun _ h u _ ↦ h _ (F.tt u)

lemma stable (r : Dance G A) : (F.tor r).Stable (r.fixed F.Q) := by
  intro u x hx g hg
  have e := congrArg (r (F.t u)) (hx _ (F.norm u g hg))
  rwa [r.mul, r.mul, r.act_inv] at e

lemma tor_cop (p : Nat.Primes) : Nat.Coprime (Nat.card (ZMod p)ˣ) p := by
  rw [Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card]
  exact ((p.2.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt p.2.one_lt)
    (Nat.sub_lt p.2.pos Nat.one_pos))).symm

variable [Finite G]

lemma borel (hs : F.Sun r) (h : Pale p A) (a : r.Airy F.Q) :
    logSize (r.fixed F.B) = logSize (F.tor r).still - logSize A / p := by
  have := h.fin
  obtain ⟨f,v,hf⟩ := ((F.tor r).sync_sub (F.stable r)).retract
    (tor_cop p) h (r.fixed _).subtype_injective
  have bij := a.bij F.ord h hf
  let b := r.breeze F.Q f
  let d := f.comp (r.delta F.q)
  let c (u) : F.Q := ⟨_,F.norm u _ F.q.2⟩
  let r' := (F.tor r).sub (F.stable r)
  have eq (x) (u) :
      d ((F.tor r) u x) = r' u (b x (c u) - f x) := by
    rw [map_sub]
    change f (r F.q (r (F.t u) x) - (F.tor r) u x) =
      ((F.tor r).sub (F.stable r)) u (f (r _ x)) -
      ((F.tor r).sub (F.stable r)) u (f x)
    rw [← v,← v,map_sub]
    change _ = f (r _ (r (_ * _ * _) x)) - _
    rw [r.mul, r.mul, r.act_inv]
  have size : logSize A / p = logSize (r.fixed F.Q) := by
    rw [logSize,logSize,Nat.card_congr (.ofBijective _ bij),Nat.card_fun,F.ord,
      Nat.cast_pow,Real.log_pow,mul_comm,mul_div_cancel_right₀ _ (by exact_mod_cast p.2.ne_zero)]
  rw [size,eq_sub_iff_add_eq]
  refine (logSize_ses (i := AddSubgroup.inclusion (F.to_tor r))
    (j := d.comp ((F.tor r).still.subtype)) (fun _ _ h ↦ ?_) ?_ ?_).symm
  · exact Subtype.ext (congrArg (F.tor r).still.subtype h)
  · intro y
    obtain ⟨x,hx⟩ := bij.surjective (fun g ↦ if g = F.q then y else 0)
    change b x = _ at hx
    have hfx : f x = 0 := by
      have be : b x 1 = 0 := by
        rw [hx]
        exact ite_eq_right (fun h ↦ F.ne (congrArg Subtype.val h.symm))
      rwa [breeze_apply,F.Q.coe_one,r.one] at be
    let _ := Fintype.ofFinite (⊤ : Subgroup (ZMod p)ˣ)
    refine ⟨⟨_,(F.tor r).sweep_fixed ⊤ x⟩,?_⟩
    change d ((F.tor r).sweep _ x) = y
    rw [sweep_apply,map_sum,Finset.sum_eq_single 1]
    · have c1 : c 1 = F.q := Subtype.ext (by simp [c])
      rw [eq,hfx,sub_zero,hx]
      simp [c1]
    · intro u _ ne
      have cu : c u ≠ F.q := fun eq ↦ ne (Subtype.ext
        ((F.orbit _ F.q.2 F.ne).unique (congrArg Subtype.val eq) (by simp)))
      rw [eq,hfx,sub_zero,hx]
      simp only [ite_eq_right cu,map_zero]
    · simp
  · rintro ⟨x,hx⟩
    constructor
    · intro (hz : d x = 0)
      have ex : x = (f x).val := by
        apply bij.injective
        funext g
        rw [breeze_apply (f x).val,(f x).2 _ g.2]
        change b x g = f ((r.fixed F.Q).subtype (f x))
        rw [hf]
        by_cases hg : g.val = 1
        · rw [breeze_apply,hg,r.one]
        obtain ⟨u,hu⟩ := (F.orbit _ g.2 hg).exists
        have eu := eq x u
        rw [still_mem.mp hx,hz,show c u = g from Subtype.ext hu] at eu
        exact sub_eq_zero.mp (r'.injective u (eu.symm.trans (map_zero _).symm))
      have hq : x ∈ r.fixed F.Q := by rw [ex]; exact (f x).2
      exact ⟨⟨_,F.in_B hs hq hx⟩,rfl⟩
    · rintro ⟨y,hy⟩
      rw [← hy]
      change f (r F.q y.val - y.val) = 0
      rw [y.2 _ (F.tq F.q.2),sub_self,map_zero]

def roll (r : Dance G A) : A →+ A :=
  AddMonoidHom.id _ + (r.sweep F.Q).comp (r F.w)

lemma roll_apply (x : A) : F.roll r x = x + r.sweep F.Q (r F.w x) := rfl

lemma roll_map (u : r.Sync s i) (x : A) : i (F.roll r x) = F.roll s (i x) := by
  rw [roll_apply,roll_apply,map_add,u.map_sweep,u]

lemma roll_still (h : Pale p A) {x : A} (hx : x ∈ r.still) : F.roll r x = x := by
  have fx := still_mem.mp hx
  rw [roll_apply,fx,r.sweep_card F.Q (fun g _ ↦ fx g),F.ord,h.kills,add_zero]

lemma roll_mem {x : A} (hx : x ∈ r.fixed F.B) : F.roll r x ∈ r.still := by
  intro g _
  let d : Option F.Q → G := fanStep F.w
  choose σ hσ using fun j ↦ (F.cell (g * d j)).exists
  have inj : Injective σ := by
    intro j k eq
    have hk := F.B.mul_mem (F.B.inv_mem (hσ j)) (hσ k)
    change ((d (σ j))⁻¹ * _)⁻¹ * ((d (σ k))⁻¹ * _) ∈ F.B at hk
    rw [eq] at hk
    have : (d j)⁻¹ * d k ∈ F.B := by
      simpa [mul_inv_rev,mul_assoc] using hk
    exact (F.cell (d k)).unique this (show (d k)⁻¹ * d k ∈ F.B from by simp)
  let _ := Fintype.ofFinite F.Q
  have sum : F.roll r x = ∑ j, r (d j) x := by
    rw [roll_apply,sweep_apply,Fintype.sum_option]
    simp only [d,fanStep,Dance.one,Dance.mul]
  rw [sum,map_sum]
  refine Fintype.sum_equiv (.ofBijective _ (Finite.injective_iff_bijective.mp inj)) _ _ (fun j ↦ ?_)
  change _ = r (d (σ j)) x
  exact r.injective (d (σ j))⁻¹ (by rw [inv_act,← r.mul g,← r.mul]; exact hx _ (hσ j))

def stein (r : Dance G A) := r.fixed F.B ⊓ (F.roll r).ker

lemma stein_map (u : r.Sync s i) {x : A} (hx : x ∈ F.stein r) :
    i x ∈ F.stein s :=
  ⟨u.map_fixed hx.1,(F.roll_map u x).symm.trans
    ((congrArg i (show F.roll r x = 0 from hx.2)).trans i.map_zero)⟩

lemma stein_size (h : Pale p A) (r : Dance G A) :
    logSize (r.fixed F.B) = logSize (F.stein r) + logSize r.still := by
  have := h.fin
  let d := ((F.roll r).comp (r.fixed F.B).subtype).codRestrict _ (fun x ↦ F.roll_mem x.2)
  have le : F.stein r ≤ r.fixed F.B := inf_le_left
  refine logSize_ses (i := AddSubgroup.inclusion le) (j := d)
    (fun _ _ eq ↦ Subtype.ext (congrArg (r.fixed _).subtype eq)) ?_ ?_
  · exact fun x ↦ ⟨⟨x,fun g _ ↦ still_mem.mp x.2 g⟩,Subtype.ext (F.roll_still h x.2)⟩
  · intro x; rw [Subtype.ext_iff]
    change F.roll r x.val = 0 ↔ _
    exact ⟨fun hx ↦ ⟨⟨_,x.2,hx⟩,rfl⟩,by rintro ⟨a,rfl⟩; exact a.2.2⟩

lemma stein_lift (h : Pale p A) (hs : F.Sun r)
    (u : r.Sync s i) (onto : Surjective i) {y : B} (hy : y ∈ F.stein s) :
    ∃ x ∈ F.stein r, i x = y := by
  let sub := (F.tor r).sub (F.stable r)
  have v : sub.Sync (F.tor s) (i.comp (r.fixed F.Q).subtype) :=
    fun _ _ ↦ u ..
  have ky : F.roll s y = 0 := hy.2
  obtain ⟨x,hx,ex⟩ := v.reach (tor_cop p) (h.surj onto) (F.to_tor _ hy.1) (by
    obtain ⟨a,ha⟩ := onto (-(s F.w y))
    rw [roll_apply,← eq_neg_iff_add_eq_zero] at ky
    exact ⟨⟨_,r.sweep_fixed F.Q a⟩,
      show i (r.sweep _ a) = y from by rw [u.map_sweep,ha,map_neg,← ky]⟩)
  have bx := F.in_B hs x.2 (fun g hg ↦ congrArg (r.fixed F.Q).subtype (hx g hg))
  change i x.val = y at ex
  have rr := F.roll_mem bx
  refine ⟨x.val - F.roll r x.val, ⟨(r.fixed _).sub_mem bx (fun g _ ↦ still_mem.mp rr g),?_⟩,?_⟩
  · change F.roll r _ = 0
    rw [map_sub,F.roll_still h rr,sub_self]
  · rw [map_sub,F.roll_map u,ex,ky,sub_zero]

def readCost (r : Dance G A) :=
  logSize (F.tor r).still - logSize A / p - logSize (F.stein r)

lemma cost_eq (hs : F.Sun r) (h : Pale p A) (a : r.Airy F.Q) :
    F.readCost r = logSize r.still := by
  rw [readCost,← F.borel hs h a,F.stein_size h,add_sub_cancel_left]

lemma cost_add (e : Short r s t i j) (hs : F.Sun s) (h : Pale p B) :
    F.readCost s = F.readCost r + F.readCost t := by
  have := h.fin
  have short : Short (F.tor r) (F.tor s) (F.tor t) i j :=
    ⟨fun _ ↦ e.left _,fun _ ↦ e.right _,e.inj,e.surj,e.exact⟩
  have et : logSize (F.tor s).still = logSize (F.tor r).still + logSize (F.tor t).still :=
    (stillTest (tor_cop p)).cost h short
  have ea : logSize (F.stein s) = logSize (F.stein r) + logSize (F.stein t) := by
    refine logSize_sub_ses e ?_ (fun _ hb ↦ F.stein_map e.right hb)
      (fun _ hc ↦ F.stein_lift h hs e.right e.surj hc)
    intro x
    exact ⟨fun hx ↦ ⟨(e.left.fixed_iff e.inj _ _).mp hx.1,
        show F.roll r x = 0 from e.inj (by rw [map_zero,F.roll_map e.left]; exact hx.2)⟩,
      fun hx ↦ F.stein_map e.left hx⟩
  rw [readCost,readCost,readCost,et,ea,logSize_ses e.inj e.surj e.exact,add_div]
  abel

def test : Test p G where
  val r := F.readCost (F.eye.light r)
  cost h e := F.cost_add (F.eye.light_cost e (h.surj e.surj)) (F.light_sun _) (h.sub _)

lemma test_eq (h : Pale p A) (a : (F.eye.light r).Airy F.Q) :
    F.test.val r = logSize r.still :=
  (F.cost_eq (F.light_sun _) (h.sub _) a).trans (F.eye.light_size r)
