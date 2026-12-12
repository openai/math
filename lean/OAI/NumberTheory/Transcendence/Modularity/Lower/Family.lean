module

public import OAI.NumberTheory.Transcendence.Modularity.Lower.Spec
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Applications
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Fourier
import OAI.NumberTheory.Transcendence.Modularity.TesterFrob

/-!
# The families used to lower level

Part of the proof of `Modularity.Lower`.

Start with a panel of basic probes and a distinguished prime with diamond probe;
suppose there is no residual occurrence when this probe is replaced by spherical.
We will vary both auxiliary level and weight against this negative hypothesis.
Here we:
* establish stability of this non-occurrence and the resulting gap-vanishing test;
* pick local vectors realizing all the probes on a family; use p-depleted vectors
  at p and normalized vectors at all good primes;
* pick pure vectors realizing the corresponding product of Whittaker functions;
* prove that we can interpolate the gap, simultaneously imposing zeros on
  any finite list of packets with the offending probes, using good Hecke data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Lower
open Nat (Primes)
open Arith Arith.Local Filter


structure Base (p : Primes) where
  hp : p.val ≠ 2
  ρ : Res p
  good : ρ.Good
  S : Finset Primes
  p_mem : p ∈ S
  P : Panel
  tame : P.Tame p
  basic : P.Basic
  support : P.Supported S
  s : Primes
  s_mem : s ∈ S
  ne : s ≠ p
  hs : 2 < s.val
  χ : GLq.XT s
  pow : χ ^ p.val = 1
  dia : P s = .dia χ 1
  not_fires : ¬(P.set s .sph).Fires ρ

structure TW (p q : Primes) where
  η : GLq.XT q
  θ : GLq.XT q
  primary : ∃ d : ℕ, η ^ (p.val ^ d) = 1 ∧ θ ^ (p.val ^ d) = 1

variable {p q : Primes}

def TW.probe (a : TW p q) : Probe q := .dia a.η a.θ

structure Family (b : Base p) (I : Type) where
  Q : Finset Primes
  disjoint : Disjoint Q b.S
  gap : ∀ q ∈ Q, b.ρ.gap q ≠ 0
  e : I → Entry
  r : I → GR GQ (OBar p)
  res : ∀ i, (e i).Residual b.ρ
  att : ∀ i, (e i).Attached b.ρ (r i)
  base : ∀ i, ∀ q ∉ Q, (b.P q).Hits p (e i)
  tw : I → ∀ q ∈ Q, TW p q
  aux : ∀ i, ∀ q (hq : q ∈ Q), (tw i q hq).probe.Hits p (e i)

lemma TW.agree (a : TW p q) : Probe.Agree p a.probe .iw := by
  obtain ⟨d,hη,hθ⟩ := a.primary
  refine .char fun g => (Red.of_prime_pow (n := d) ?_).close (Red.one p)
  rw [GLq.dia_apply, mul_pow, ← MonoidHom.pow_apply, ← MonoidHom.pow_apply, hη,hθ]
  simp

variable {b : Base p} {I : Type} (F : Family b I)

namespace Family

def panel (i : I) : Panel :=
  fun q => if h : q ∈ F.Q then (F.tw i q h).probe else b.P q

/-- Bad primes away from p. -/
def bad := (b.S.erase p) ∪ F.Q

def Good (q : Primes) : Prop := q ∉ b.S ∧ q ∉ F.Q

lemma out_of_mem (h : q ∈ b.S) : q ∉ F.Q :=
  Finset.disjoint_left.mp F.disjoint.symm h

lemma s_out : b.s ∉ F.Q := F.out_of_mem b.s_mem

lemma p_not_bad : p ∉ F.bad := by simp [bad, F.out_of_mem b.p_mem]

lemma s_bad : b.s ∈ F.bad := by simp [bad,b.ne,b.s_mem]

lemma good_iff : F.Good q ↔ q ≠ p ∧ q ∉ F.bad := by
  rcases eq_or_ne q p with rfl|hne
  · simp [Good,b.p_mem]
  · simp [Good,bad,hne]

lemma cof : ∀ᶠ q in cofinite, F.Good q :=
  b.S.eventually_cofinite_notMem.and F.Q.eventually_cofinite_notMem

lemma panel_base (i) (h : q ∉ F.Q) : F.panel i q = b.P q := dite_eq_right h

lemma panel_tw (i) (h : q ∈ F.Q) : F.panel i q = (F.tw i q h).probe := dite_eq_left h

lemma panel_s (i) : F.panel i b.s = .dia b.χ 1 :=
  (F.panel_base i F.s_out).trans b.dia

lemma hits (i) : (F.panel i).Hits p (F.e i) := by
  intro q
  by_cases h : q ∈ F.Q
  · rw [F.panel_tw i h]
    exact F.aux i q h
  · rw [F.panel_base i h]
    exact F.base i q h

lemma basic (i) : (F.panel i).Basic := by
  intro q
  by_cases h : q ∈ F.Q
  · rw [F.panel_tw i h]; exact Probe.dia_basic ..
  · rw [F.panel_base i h]; exact b.basic q

variable {F} in
lemma Good.sph (h : F.Good q) (i : I) : F.panel i q = .sph :=
  (F.panel_base i h.2).trans (b.support _ h.1)

lemma tame (i) : (F.panel i).Tame p := by
  refine ⟨F.cof.mono fun _ h => h.sph i, fun q hne => ?_⟩
  by_cases h : q ∈ F.Q
  · rw [F.panel_tw i h]; exact Probe.dia_good ..
  · rw [F.panel_base i h]; exact b.tame.good _ hne

variable {F}

lemma Good.ne (h : F.Good q) : q ≠ p := (F.good_iff.mp h).1

lemma Good.ne_s (h : F.Good q) : q ≠ b.s := (ne_of_mem_of_not_mem b.s_mem h.1).symm

variable [Packets]

lemma Good.packet (h : F.Good q) (i : I) : (F.e i).Good q :=
  (F.hits i).good (h.sph i)

/-! ### The test for vanishing gap -/

variable (F) [GLq.Theory] [Pat.Counts] [Weighted]

lemma not_fires (i) : ¬ ((F.panel i).set b.s .sph).Fires b.ρ := by
  let a : Panel.Diamonds p 0 Unit F.Q := fun _ _ => 1
  have h := b.tame.set (Probe.sph_good (q := b.s))
  have hf : (b.P.set b.s .sph).Fresh p F.Q := by
    intro q hq
    have ho := Finset.disjoint_left.mp F.disjoint hq
    exact ⟨(ne_of_mem_of_not_mem b.p_mem ho).symm, b.support.set b.s_mem _ q ho⟩
  rw [Panel.fires_iff_of_agree b.good ((F.tame i).set Probe.sph_good) (h.tw a a 1),
    h.fires_tw_iff a a hf b.good F.gap]
  · exact b.not_fires
  intro q _
  by_cases hs : q = b.s
  · subst q
    rw [Panel.tw_out _ _ _ _ F.s_out,Panel.set_self,Panel.set_self]
    exact .refl _
  rw [Panel.set_ne _ hs]
  by_cases hm : q ∈ F.Q
  · rw [Panel.tw_one_mem _ _ _ hm, F.panel_tw i hm]
    exact TW.agree _
  · rw [Panel.tw_out _ _ _ _ hm,Panel.set_ne _ hs,F.panel_base i hm]
    exact .refl _

lemma gap_zero (i) {e : Entry} {r} (he : e.Residual b.ρ) (hr : e.Attached b.ρ r)
    (ht : ((F.panel i).set b.s .iw).Tests p e) :
    r.gap b.s = 0 := by
  refine hr.gap_zero b.good b.ne (by simpa using ht b.s b.ne) fun hs => F.not_fires i ?_
  refine Panel.Tests.fires ?_ b.good ((F.tame i).set Probe.sph_good) he
  simpa using ht.set ((Probe.sph_hits e).mpr hs)

end Family

/-! ### Choosing pure vectors -/

def Passes (a : Probe q) (π : Rep.{0} ℂ (GLq q)) (v : π) : Prop :=
  ∃ t, a = .basic t ∧ ∃ f : t.Hom π, ∃ x, f x = v

namespace Passes

variable {a : Probe q} {π σ : Rep.{0} ℂ (GLq q)} {v : π}

lemma map (h : Passes a π v) (f : π.Hom' σ) : Passes a σ (f v) := by
  obtain ⟨t,rfl,m,x,rfl⟩ := h
  exact ⟨t,rfl,t.homMap f m,x,rfl⟩

lemma map_K (h : Passes a π v) (ha : a.Good) (f : π →ₗ[ℂ] σ)
    (hf : ∀ g ∈ GLq.K q, ∀ x, f (π.ρ g x) = σ.ρ g (f x)) :
    Passes a σ (f v) := by
  obtain ⟨t,rfl,m,x,rfl⟩ := h
  refine ⟨t,rfl,LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (f.comp m.toLinearMap) ?_, x,rfl⟩
  intro g y
  change f (m _) = _
  rw [m.isIntertwining]
  exact hf g (ha g.property) _

lemma hom {t} (h : Passes (.basic t) π v) : ∃ f : t.Hom π, ∃ x, f x = v := by
  obtain ⟨u,e,d⟩ := h
  exact (Probe.basic.inj e).symm ▸ d

lemma fixed {t} (h : Passes (.basic t) π v) : v ∈ π.Fixed t.ker := by
  obtain ⟨f,x,rfl⟩ := h.hom
  exact t.hom_mem_fixed f x

lemma triv {H} (co : Subgroup.IsCO H) :
    Passes (.basic (.triv ℂ co)) π v ↔ v ∈ π.Fixed H := by
  constructor
  · intro h; simpa only [Test.triv_ker] using h.fixed
  · intro h
    obtain ⟨f,e⟩ := (Test.trivHom co π).surjective ⟨v,h⟩
    refine ⟨_,rfl,f,Pi.single (0 : Fin 1) 1, ?_⟩
    exact congrArg Subtype.val e

lemma sph : Passes .sph π v ↔ v ∈ π.Fixed (GLq.K q) := triv _
lemma iw : Passes .iw π v ↔ v ∈ π.Fixed (GLq.I q) := triv _

lemma dia {χ ψ} (h : Passes (.dia χ ψ) π v) (g : GLq.I q) :
    π.ρ g v = GLq.dia q χ ψ g • v := by
  unfold Probe.dia at h
  obtain ⟨f,x,rfl⟩ := h.hom
  refine (f.isIntertwining _ _ g x).symm.trans ?_
  rw [Test.ofChar_rep, map_smul]

variable [Packets] {e : Entry}

lemma find (ha : a.Basic) (hh : a.Hits p e) :
    ∃ v, v ≠ 0 ∧ Passes a (e.loc q) v := by
  obtain ⟨t,rfl⟩ := ha
  obtain ⟨f,x,hx⟩ := (t.mult_pos_iff (e.generic q).adm).mp hh
  exact ⟨_,hx,t,rfl,f,x,rfl⟩

lemma hits {w} (h : Passes a (e.loc q) w) (hn : w ≠ 0) : a.Hits p e := by
  obtain ⟨t,rfl,f,x,rfl⟩ := h
  exact (t.mult_pos_iff (e.generic q).adm).mpr ⟨f,x,hn⟩

end Passes

structure LocalChoice (i : I) (q : Primes) (x : (F.e i).loc q) : Prop where
  nz : q ≠ p → x ≠ 0
  pass : q ≠ p → Passes (F.panel i q) ((F.e i).loc q) x
  spherical : F.Good q → x ∈ ((F.e i).loc q).Fixed (GLq.K q) ∧ (F.e i).L q x = 1
  depleted : q = p → ∀ y,
    (F.e i).L q (((F.e i).loc q).ρ (GLq.a q y) x) = if GLq.ordq q y = 0 then 1 else 0

structure Vectors where
  u (i : I) (q : Primes) : (F.e i).loc q
  loc (i q) : LocalChoice F i q (u i q)
  v (i : I) : (F.e i).gl
  pure (i) : (F.e i).IsPure (u i) (v i)
  W_gl (i) (g) :
    (F.e i).W ((F.e i).gl.ρ g (v i)) =
      ∏ᶠ q, (F.e i).L q (((F.e i).loc q).ρ (g q) (u i q))

lemma Family.local_choice [Packets] [GLq.Whittaker] (i : I) (q) :
    ∃ x, LocalChoice F i q x := by
  by_cases hg : F.Good q
  · obtain ⟨x,hx,hL⟩ := (F.e i).exists_spherical (hg.packet i)
    refine ⟨x, fun _ => ?_, fun _ => ?_, fun _ => ⟨hx,hL⟩, fun e => (hg.ne e).elim⟩
    · rintro rfl; simp at hL
    · rwa [hg.sph i, Passes.sph]
  by_cases hp : q = p
  · obtain ⟨m,hm⟩ := (Probe.eventually_prin_hits p q (F.e i)).exists
    obtain ⟨_,hd⟩ := GLq.Whittaker.deplete q m
    obtain ⟨x,-,hx⟩ := hd _ ((F.e i).generic q) ((Probe.prin_hits ..).mp hm) _
      ((F.e i).L_whitt q) ((F.e i).L_ne q)
    exact ⟨x, fun h => (h hp).elim, fun h => (h hp).elim, fun h => (hg h).elim, fun _ => hx⟩
  · obtain ⟨x,nz,hx⟩ := Passes.find (F.basic i q) (F.hits i q)
    exact ⟨x, fun _ => nz, fun _ => hx, fun h => (hg h).elim, fun h => (hp h).elim⟩

theorem Family.vectors [Packets] [Bridge] [ProductTheory] [GLq.Whittaker] :
    Nonempty (Vectors F) := by
  choose u hu using F.local_choice
  choose v pure W using fun i => (F.e i).fourier (u i)
    (F.cof.mono fun q h => (hu i q).spherical h)
  exact ⟨u,hu,v,pure,W⟩

namespace Vectors

variable {F} (V : Vectors F)

lemma pass_gl (h : q ≠ p) (i) :
    Passes (F.panel i q) ((F.e i).gl.pull (GLAd.single q)) (V.v i) := by
  obtain ⟨f,hf⟩ := V.pure i q
  have hh := ((V.loc i q).pass h).map f
  rwa [hf] at hh

end Vectors

/-! ### The tester as a ring of tuples -/

namespace Family

def embed : tester (OBar p) F.r →+* (I → ℂ) :=
  RingHom.pi fun i => (oToC p).comp (tester.eval _ F.r i).toRingHom

lemma embed_injective : Function.Injective F.embed :=
  fun _ _ h => Subtype.ext (funext fun i => oToC_injective p (congrFun h i))

def T := F.embed.range

lemma const_mem {x} (hx : Integral p x) : (fun _ => x) ∈ F.T := by
  obtain ⟨a,rfl⟩ := hx.exists_oToC
  exact ⟨algebraMap _ _ a,rfl⟩

def tr (g : GQ) (i) := oToC p ((F.r i).tr g)

def det (g : GQ) (i) := oToC p ((F.r i).det g).val

def X (i) := oToC p ((F.r i).gap b.s)

lemma tr_mem (g) : F.tr g ∈ F.T := ⟨tester.tr _ _ _, rfl⟩

lemma det_mem (g) : F.det g ∈ F.T := ⟨tester.det _ _ _, rfl⟩

lemma X_mem : F.X ∈ F.T := ⟨tester.gap _ _ _,rfl⟩

lemma qinv_mem (h : q ≠ p) : (fun _ => (q.val : ℂ)⁻¹) ∈ F.T := by
  have hn : (q.val : ZMod p) ≠ 0 := b.good.det_frob h ▸ Units.ne_zero _
  exact F.const_mem ((Red.natCast p q.val).inv hn).integral

variable {F} [Packets]

lemma Good.T_mem (h : F.Good q) : (fun i => (F.e i).T q) ∈ F.T := by
  convert F.tr_mem (FrobQ q) using 1
  exact funext fun i => ((F.att i).trace_frob h.ne (h.packet i)).symm

lemma Good.S_mem (h : F.Good q) : (fun i => (F.e i).S q) ∈ F.T := by
  convert F.T.mul_mem (F.qinv_mem h.ne) (F.det_mem (FrobQ q)) using 1
  funext i
  rw [Pi.mul_apply, det,oToC_apply,(F.att i).det_frob h.ne (h.packet i),
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr q.prop.ne_zero)]

end Family

/-! ### Interpolation -/

structure Rich (p : Primes) {U : Type} (e : U → Entry) (A : Subring (U → ℂ)) : Prop where
  const : ∀ x, Integral p x → (fun _ => x) ∈ A
  cof : ∀ᶠ q in cofinite, (fun i => (e i).T q) ∈ A ∧ (fun i => (e i).S q) ∈ A

namespace Rich

variable {U : Type} {e : U → Entry} {A : Subring (U → ℂ)} (h : Rich p e A) {ρ : Res p}

include h

lemma separates {i j : U} (hi : (e i).Residual ρ) (hj : ¬ (e j).Residual ρ) :
    ∃ x ∈ A, x i = 1 ∧ x j = 0 := by
  -- No integrality at j is needed.
  obtain ⟨x,hx,hi',hne⟩ : ∃ x ∈ A, Integral p (x i) ∧ ¬ Close p (x j) (x i) := by
    by_contra! hh
    apply hj
    filter_upwards [hi,h.cof] with q hq hm
    exact ⟨(hh _ hm.1 hq.1.integral).red hq.1, (hh _ hm.2 hq.2.integral).red hq.2⟩
  have hm : Integral p (x j - x i)⁻¹ := by
    rw [Integral,map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt hne)
  refine ⟨_, A.sub_mem A.one_mem (A.mul_mem (A.sub_mem hx (h.const _ hi')) (h.const _ hm)),
    by simp, ?_⟩
  simp [mul_inv_cancel₀ (sub_ne_zero.mpr (show x j ≠ x i from by grind [Close.refl]))]

variable [Finite U]

lemma mask (ρ : Res p) :
    ∃ x ∈ A, (∀ i, (e i).Residual ρ → x i = 1) ∧ (∀ i, ¬ (e i).Residual ρ → x i = 0) := by
  let s := {i // (e i).Residual ρ}
  let t := {i // ¬ (e i).Residual ρ}
  let := Fintype.ofFinite s
  let := Fintype.ofFinite t
  choose y hy h1 h0 using fun (i : s) (j : t) => h.separates i.property j.property
  refine ⟨1 - ∏ i, (1 - ∏ j, y i j), A.sub_mem A.one_mem
    (prod_mem fun i _ => A.sub_mem A.one_mem (prod_mem fun j _ => hy i j)), ?_, ?_⟩
  · intro i hi
    simp only [Pi.sub_apply,Pi.one_apply,Finset.prod_apply,sub_eq_self]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨i,hi⟩ : s)) (sub_eq_zero.mpr ?_)
    exact (Finset.prod_eq_one fun j _ => h1 _ j).symm
  · intro j hj
    simp only [Pi.sub_apply,Pi.one_apply,Finset.prod_apply]
    rw [Finset.prod_eq_one, sub_self]
    intro i _
    rw [Finset.prod_eq_zero (Finset.mem_univ (⟨j,hj⟩ : t)) (h0 i _), sub_zero]

omit [Finite U] in
lemma interpolate [FrobeniusDensity] {J : Type} [Finite J] (w : J → U)
    (r : J → GR GQ (OBar p)) (hr : ∀ j, (e (w j)).Attached ρ (r j))
    {x} (hx : x ∈ tester (OBar p) r) :
    ∃ y ∈ A, ∀ j, y (w j) = oToC p (x j) := by
  let B : Subalgebra (OBar p) (J → OBar p) := {
    carrier := {x | ∃ y ∈ A, ∀ j, y (w j) = oToC p (x j)}
    algebraMap_mem' a := ⟨_, h.const _ (integral_oToC a), fun _ => rfl⟩
    add_mem' := by
      rintro _ _ ⟨_,ha,ea⟩ ⟨_,hb,eb⟩
      exact ⟨_, A.add_mem ha hb, by simp [ea,eb]⟩
    mul_mem' := by
      rintro _ _ ⟨_,ha,ea⟩ ⟨_,hb,eb⟩
      exact ⟨_, A.mul_mem ha hb, by simp [ea,eb]⟩
  }
  have hg : ∀ᶠ q in cofinite, ∀ j, (e (w j)).Good q :=
    eventually_all.mpr fun j => (e (w j)).f.good_cofinite
  refine tester.le_of_frob (A := B) (fun j => (hr j).continuous) ?_ hx
  filter_upwards [hg,h.cof,eventually_cofinite_ne p] with q hq hm hn
  exact ⟨⟨_, hm.1, fun j => ((hr j).trace_frob hn (hq j)).symm⟩,
    ⟨_, A.mul_mem (h.const _ (.natCast p q)) hm.2, fun j => ((hr j).det_frob hn (hq j)).symm⟩⟩

end Rich

/-- A good Hecke polynomial giving the gap on the family, killing an arbitrary finite
list of packets with prescribed probes (with Iwahori at s instead). Formulated using
any subring of tuples containing good Hecke data, to enact the polynomial conveniently
on forms later. -/
theorem Family.interpolate [FrobeniusDensity] [Pat.Counts] [Packets] [GLq.Theory] [Weighted]
    [Finite I] {J : Type} [Finite J] (e : J → Entry)
    (he : ∀ j, ∃ i, ((F.panel i).set b.s .iw).Tests p (e j))
    {A} (h : Rich p (Sum.elim F.e e) A) :
    Sum.elim F.X (fun _ => 0) ∈ A := by
  let K := {j // (e j).Residual b.ρ}
  choose r hr using fun j : K => j.property.exists_attached b.good
  obtain ⟨y,hy,ey⟩ := h.interpolate (Sum.map id (Subtype.val : K → J)) (Sum.elim F.r r)
    (by rintro (i|j); exact F.att i; exact hr j)
    (ρ := b.ρ) (tester.gap_mem _ _ b.s)
  obtain ⟨z,hz,h1,h0⟩ := h.mask b.ρ
  convert A.mul_mem hy hz using 1
  funext u
  cases u with
  | inl i =>
    rw [Pi.mul_apply,h1 (.inl i) (F.res i), mul_one]
    exact (ey (.inl i)).symm
  | inr j =>
    rw [Pi.mul_apply,Sum.elim_inr]
    by_cases hj : (e j).Residual b.ρ
    · obtain ⟨i,hi⟩ := he j
      rw [show y (.inr j) = oToC p ((r ⟨j,hj⟩).gap b.s) from ey (.inr ⟨j,hj⟩),
          F.gap_zero i hj (hr ⟨j,hj⟩) hi, map_zero, zero_mul]
    · rw [h0 (.inr j) hj, mul_zero]

end OAI.NumberTheory.Transcendence.Modularity.Lower
