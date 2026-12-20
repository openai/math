module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Fees

/-!
# Lowering depth by spin norm

We lower the q-depth j of a page by taking the norm over the spin
group at depth j (its image at the starting depth). This produces
correct level by the fixed-function criterion. It preserves mildness
by simultaneous trivialization over a finite orbit of valuations.

This operation will serve to

* refine an invariance hypothesis on a class into having a
  representative at that depth, up to suitable multiplier,
* average a non-invariant class in our lifting argument.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {p q : Primes}

variable {n d : ℕ} {w : V p} {f : X}

namespace Page

variable {j : ℕ}

/-- Lower depth. -/
def pare (A : Page q) (l : j ≤ A.n) : Page q :=
  ⟨A.toTerrace,A.N,A.tame,A.step,j,(frost_mono l).trans A.ground⟩

variable {A : Page q}

lemma pare_n (l : j ≤ A.n) : (A.pare l).n = j := rfl

lemma pare_le (l : j ≤ A.n) : A.pare l ≤ A :=
  ⟨mul_dvd_mul dvd_rfl (pow_dvd_pow _ l),le_rfl⟩

/-- Norm at spin depth j. -/
def convoy (A : Page q) (j : ℕ) (f : X) :=
  ∏ i : A.Fleet j, helm i.reel • f

/-- Additive counterpart. -/
def passengers (A : Page q) (j : ℕ) (w : V p) :=
  ∑ i : A.Fleet j, cxCV (helm i.reel) • w

variable [FiberAPI]

lemma lower_depth (l : j ≤ A.n) (m : f ∈ A.F)
    (h : ∀ g : Reel q, g.1 ∈ ball q j → helm g • f = f) :
    f ∈ (A.pare l).F := by
  refine (A.pare l).mem_F.mpr ⟨Deck.quiet.mp (fun a d => ?_), A.coeff m⟩
  let g : Reel q := ⟨_,Deck.wind_det d q⟩
  have g0 : g.1 ∈ Level.full (A.pare l).M q := Deck.level d q trivial
  rw [(A.pare l).slot] at g0
  have d0 : a ∈ deck A.N := Deck.anti (A.pare l).N_dvd d
  have d1 := helm_deck g A.tame
  exact (Deck.agree d0 d1
    (A.wind_res d0 d1 (by rw [wind_helm, KA.single_self])) (A.level m)).trans (h g g0)

lemma held_of (r : Rep n w f) (ne : n ≠ 0) (m : f ∈ A.F) :
    Glacier.Held q (ball q A.n) w := by
  intro k e z
  have d : helm (q := q) ⟨k,e⟩ ∈ deck A.M := by
    rw [mem_deck,helm_ga,Level.hereK_mem_ga,A.slot]
    exact ⟨z,rfl⟩
  have t := r.smul (helm (q := q) ⟨k,e⟩)
  rw [Deck.fixed d (A.level m),helm_cv] at t
  exact t.unique r ne

lemma convoy_mem (l : j ≤ A.n) (m : f ∈ A.F) : A.convoy j f ∈ (A.pare l).F := by
  refine lower_depth l (A.safe.box.prod_mem (fun _ _ => A.staysF _ (helm_mem _) m)) (fun g k => ?_)
  rw [convoy,← companion_apply,map_prod]
  refine Eq.trans ?_ (Equiv.prod_comp (Equiv.mulLeft (A.join g k)) (fun i : A.Fleet j => helm i.reel • f))
  apply Finset.prod_congr rfl
  intro i _
  rw [companion_apply,← mul_smul, ← map_mul]
  refine A.helm_agree ?_ m
  rw [Fleet.res,Subgroup.coe_mul (H := GL2.det.ker),map_mul,Fleet.res]
  rfl

omit [FiberAPI] in
lemma _root_.OAI.NumberTheory.RankCircuits.XL.Fiber.rep_sum {ι : Type*} (s : Finset ι)
    (f : ι → X) (w : ι → V p) (h : ∀ i ∈ s, Rep n (w i) (f i)) :
    Rep n (∑ i ∈ s, w i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact .one
  | insert _ _ u ih =>
    rw [Finset.sum_insert u, Finset.prod_insert u]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

lemma caravan (A : Page q) (j : ℕ) (r : Rep n w f) :
    Rep n (A.passengers j w) (A.convoy j f) :=
  rep_sum _ _ _ (fun _ _ => r.smul _)

omit [FiberAPI] in
lemma passenger_count (A : Page q) (h : Glacier.Held q (ball q j) w) :
    A.passengers j w = Nat.card (A.Fleet j) • w := by
  unfold passengers
  calc
    _ = ∑ _i : A.Fleet j, w :=
      Finset.sum_congr rfl fun i _ => by rw [helm_cv]; exact h _ _ i.deep
    _ = _ := by simp [Nat.card_eq_fintype_card]

lemma Mild.simultaneous (h : A.Mild n f) (pos : 0 < n)
    {S : Set (AV X)} (fin : S.Finite) (cuts : S ⊆ sky q) :
    ∃ y ∈ A.F, ∀ v ∈ S, v (f * y^n) = 1 := by
  let T := {v ∈ S | Live A.F v}
  by_cases nt : T.Nonempty
  · obtain ⟨y,m,k⟩ := patch (S := T) A.safe
      ((fin.subset (Set.sep_subset _ _)).image _) (fun _ t => t.2)
      (fun w y => w (f * y^n) = 1)
      (fun v t => by
        have hv := cuts t.1
        obtain ⟨x,hx,e⟩ := h.root v hv
        refine ⟨_,hx,v x, by mist only [e,pos], fun y hy close w _ u =>
          (u.unit A.safe (by silk [A.safe,h.mem])).mp ?_⟩
        have eq : v y = v x := by
          have : Mist.Ultra v := ⟨sky_na hv⟩
          mist only [close]
        simpa only [map_mul,map_pow,eq] using e)
    obtain ⟨_,u⟩ := nt
    have z : f * y^n ≠ 0 := by mist only [k _ u]
    refine ⟨_,m,fun v t => ?_⟩
    by_cases l : Live A.F v
    · exact k v ⟨t,l⟩
    exact dead A.safe l (by silk [A.safe,h.mem]) z
  refine ⟨_, A.safe.box.one_mem,fun v t => ?_⟩
  rw [one_pow,mul_one]
  exact dead A.safe (fun l => nt ⟨v,t,l⟩) h.mem h.ne
where
  dead {K : Span X} {v} (s : Safe K) (l : ¬ Live K v)
      {x} (m : x ∈ K) (z : x ≠ 0) : v x = 1 :=
    le_antisymm
      (le_of_not_gt fun e => l ⟨_,s.inv m, inv_ne_zero z, by mist only [e]⟩)
      (le_of_not_gt fun e => l ⟨_,m,z,e⟩)

lemma Mild.convoy (h : A.Mild n f) (pos : 0 < n) (l : j ≤ A.n) :
    (A.pare l).Mild n (A.convoy j f) := by
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun _ _ => puff_ne _ h.ne),
    convoy_mem l h.mem,fun v hv => ?_⟩
  obtain ⟨_,m,k⟩ := h.simultaneous pos
    (Set.finite_range (fun i : A.Fleet j => slide (helm i.reel)⁻¹ v))
    (by rintro _ ⟨_,rfl⟩; exact sky_slide hv (inv_mem (helm_harbor _)))
  refine ⟨_,convoy_mem l m,?_⟩
  rw [Page.convoy, Page.convoy, ← Finset.prod_pow, ← Finset.prod_mul_distrib,map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← smul_pow',← smul_mul', ← slide_inv]
  exact k _ ⟨i,rfl⟩

omit [FiberAPI] in
lemma Round.up (h : A.Round n f) {B} (l : A ≤ B) : B.Round n f :=
  h.mono (fiber_mono l.1 (Terrace.mono l.2))

open Filter

lemma Round.eventual_mild (h : A.Round n f) (pos : 0 < n) :
    ∀ᶠ B : Page q in atTop, B.Mild n f := by
  choose c _ e using fun i : A.Panel => A.ticks_value i.sail (A.safe.inv h.memF)
  choose a k using fun i => IsAlgClosed.exists_pow_nat_eq (c i) pos
  have u : ∀ᶠ B : Page q in atTop, ∀ i, constX (a i) ∈ B.F :=
    eventually_all.mpr fun i => eventual _ _
  filter_upwards [u,eventually_ge_atTop A] with B m l
  refine (h.up l).to_mild (fun s => ⟨_,m (A.panel s),?_⟩)
  rw [map_mul,← map_pow,k,s.const,← e,
    (A.same ..).mp (A.panel s).back (A.safe.inv h.memF),← map_mul,mul_inv_cancel₀ h.ne,map_one]

lemma begin_at (q) (w : V p) (j : ℕ) :
    ∃ n, Octave p n ∧ ∃ f, Rep n w f ∧ ∃ A : Page q, j ≤ A.n ∧ A.Mild n f := by
  obtain ⟨N,nN,k,f,r,h⟩ := at_cover w
  obtain ⟨B,z⟩ := cover q f
  obtain ⟨A,d,e⟩ := cofinal q N nN.ne' B.toTerrace
  have t := h.mono (full_mono d)
  have a := round (A := A) (A.mem_F.mpr ⟨t.mem,based_mono (Terrace.mono e) (B.coeff z)⟩) t
  have o := Octave.pow p k
  obtain ⟨_,l,m⟩ := ((eventually_ge_atTop (first q j)).and (a.eventual_mild o.pos)).exists
  exact ⟨_,o,_,r,_,mono_n l,m⟩

omit [FiberAPI] in
lemma Mild.pow (h : A.Mild n f) (d : ℕ) : A.Mild n (f^d) := by
  induction d with
  | zero => rw [pow_zero]; exact one
  | succ d ih => rw [pow_succ]; exact ih.mul h

lemma lower (pq : p ≠ q) (h : Glacier.Held q (ball q j) w)
    (b) (fees : ∀ A : Page q, 1 ≤ A.n → Fees q b (Nat.card (A.Fleet j))) :
    ∃ n, Octave p n ∧ ∃ f, Rep n (b • w) f ∧ ∃ A : Page q, A.n = j ∧ A.Mild n f := by
  obtain ⟨_,o,_,r,A,u,k⟩ := begin_at q w (max 1 j)
  obtain ⟨pos,l⟩ := max_le_iff.mp u
  obtain ⟨d,e⟩ := (fees A pos).pay (o.cool pq) r.kill
  rw [← e, ← A.passenger_count h]
  exact ⟨_,o,_,(A.caravan j r).nsmul d,_,pare_n l,(k.convoy o.pos l).pow d⟩

lemma depth_one (pq : p ≠ q) (h : Glacier.Held q (ball q 1) w) :
    ∃ n, Octave p n ∧ ∃ f, Rep n w f ∧ ∃ A : Page q, A.n = 1 ∧ A.Mild n f := by
  simpa only [one_smul] using lower pq h 1 fleet_one

variable [MicAPI X]

lemma Mild.depth_zero (h : A.Mild n f) (pos : 0 < n) (u : A.n = 0) :
    A.Cover n f :=
  h.cover pos fun _ k => (k.pos u).elim

end Page

lemma plain_cart [FiberAPI] [MicAPI X] (pq : p ≠ q)
    (w : V p) (h : Glacier.Held q ⊤ w) : toll q • w ∈ cart p q := by
  obtain ⟨_,o,_,r,_,z,m⟩ := Page.lower pq (j := 0)
    (fun g e _ => h g e trivial) _ (fun A d => A.fleet_size d 0)
  exact (m.depth_zero o.pos z).cartier o r

end OAI.NumberTheory.RankCircuits.XL.Fiber
