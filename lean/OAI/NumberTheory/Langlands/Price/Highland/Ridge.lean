module

public import OAI.NumberTheory.Langlands.Price.Highland.Budget
public import OAI.NumberTheory.Langlands.Price.Highland.Basin
public import OAI.NumberTheory.Langlands.Wind
import OAI.NumberTheory.Langlands.Price.Regular

/-!
# Scaled price family in the bounded localization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Highland
open Complex (I)
open Filter Topology Set
open DG CategoryTheory

variable {C : DGCat.{0}} [Stable C] {ι : Type} {U : UFrame ι}
  {K : BUP U (fun _ => C)} {p : Zoom K}

/-- Working name in this namespace. -/
abbrev Alpine (p : Zoom K) := p.Valid

def inlet (p : Zoom K) (u : ℂ) := p.price (flip u)

namespace Alpine

variable (h : Alpine p) {v w : ℂ}
include h

lemma turn (a : v ∈ uhp) (b : w ∈ uhp) :
    ∃ c, ∀ᶠ i in U.f, (p.comp v i).Close (p.comp w i) c :=
  let ⟨_,_,r⟩ := haze h.drop a
  ⟨_, (pos h).mono fun _ z => r w b _ z⟩

lemma matching (a : v ∈ uhp) : K.MatchesNow (p.comp v) :=
  h.base.of_close (h.turn (above zero_lt_one) a).choose_spec

variable [BUP.Law] [U.CI]

lemma rep (X : K.cat.Obj) : ∃ x, Nonempty (K.ob x ≅ X) :=
  h.base.valid.exists_rep X

lemma stamp (a : v ∈ uhp) {X} {x : K.pre.Obj} (e : K.ob x ≅ X) :
    (BUP.series U (p.comp v)).Stamp (p.price v) x.1 X :=
  ((h.matching a).stamp x).of_iso e

lemma trail {X} {x : K.pre.Obj} (e : K.ob x ≅ X) : Trail p x.1 X where
  toValid := h
  costs a := (h.stamp a e).tendsto_mass
  charges a := (h.stamp a e).tendsto_Z

lemma complete (a : v ∈ uhp) : (p.price v).Complete :=
  (h.matching a).complete

lemma cont : ContinuousOn p.price uhp := by
  intro v a
  obtain ⟨c,t,r⟩ := haze h.drop a
  refine tendsto_iff.mpr fun d d0 => ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (t.eventually (ge_mem_nhds d0))] with w b bw
  exact (h.matching a).fare_close (h.matching b) ((pos h).mono fun _ z => (r w b _ z).mono bw)

lemma holo : HoloOn (inlet p) uhp where
  continuousOn := h.cont.comp (fun _ a => (flip_cont a).continuousWithinAt) (fun _ => flipped)
  differentiableOn X := by
    obtain ⟨x,⟨e⟩⟩ := h.rep X
    refine DifferentiableOn.congr ?_ (fun _ a => (h.trail e).charge_sum (flipped a))
    intro v a
    apply DifferentiableAt.differentiableWithinAt
    have : DifferentiableAt ℂ flip v := (differentiableAt_id.inv (nz a)).neg
    simp only [div_eq_mul_inv]
    refine DifferentiableAt.mul ?_ ((this.neg.pow _).inv (pow_ne_zero _ (neg_ne_zero.mpr (nz (flipped a)))))
    exact DifferentiableAt.fun_sum fun _ _ => (this.pow _).const_mul _
  finite z _ := by
    choose x e using h.rep
    let f k X := scaled p (x X).1 k
    let s := Finset.range (p.D+1)
    refine ⟨_, Submodule.fg_span (s.finite_toSet.image f), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w a
    have eq : (inlet p w).Z =
        ((-(flip w))^p.d)⁻¹ • ∑ k ∈ s, (flip w)^k • f k := by
      funext X
      rw [inlet,(h.trail (e X).some).charge_sum (flipped a)]
      simp [s,f,div_eq_inv_mul,mul_comm]
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,hk,rfl⟩))

lemma basin : Basin (inlet p) where
  holo := h.holo
  regular _ a := (h.complete (flipped a)).regular
  compare _ a _ b :=
    let ⟨_,c⟩ := h.turn (flipped a) (flipped b)
    ⟨_, (h.matching (flipped a)).fare_close (h.matching (flipped b)) c⟩
  up X := by
    rintro ⟨x,y⟩ ⟨x',z⟩ a (eq : x=x') (l : y ≤ z)
    subst x'
    have b : (⟨x,z⟩ : ℂ) ∈ uhp := lt_of_lt_of_le a l
    obtain ⟨_,⟨e⟩⟩ := h.rep X
    obtain ⟨c,t,g⟩ := invert h.drop a l x
    have hz := ((t.comp h.delta).mul ((h.trail e).costs (flipped b)))
    rw [one_mul] at hz
    exact le_of_tendsto_of_tendsto ((h.trail e).costs (flipped a)) hz
      ((pos h).mono fun _ hp => g _ hp _)

lemma quiet {X} (r : p.Rigid X) : Quiet (inlet p) X := by
  obtain ⟨b,r⟩ := r
  refine ⟨Real.exp 1 * b, fun v a => ?_⟩
  obtain ⟨t,t0,ty,c⟩ := up_haze h.drop v.re v.im
  have m : (⟨v.re,t⟩ : ℂ) ∈ uhp := t0
  refine (h.basin.up (w := ⟨v.re,t⟩) X a rfl ty).trans ?_
  refine (((h.matching (flipped (above t0))).fare_close (h.matching (flipped m))
    ((pos h).mono fun _ z => c _ z)).mass X).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have z := flipped (above t0)
  change (p.price (flip (alt t))).mass X ≤ b
  convert r _ z using 4
  simp [flip,alt]

lemma cut {X A B l} (r : p.Rigid X) (a : v ∈ uhp) (b : w ∈ uhp) :
    (p.price v).IsCut l A X B → (p.price w).IsCut l A X B := by
  simpa only [inlet,flip_flip] using
    (h.basin.cut (p := l) (A := A) (B := B) (h.quiet r) (flipped a) (flipped b))

lemma cost {X} (r : p.Rigid X) (a : v ∈ uhp) :
    (p.price v).mass X = (p.price I).mass X := by
  simpa only [inlet,flip_flip] using!
    h.basin.mass_eq (h.quiet r) (flipped a) (flipped (above zero_lt_one))

lemma close (a : v ∈ uhp) : ∃ c, (p.price I).Close (p.price v) c := by
  simpa only [inlet,flip_flip] using!
    h.basin.compare _ (flipped (above zero_lt_one)) _ (flipped a)

omit h [BUP.Law] [U.CI] in
lemma rigid_of_quiet {X} (q : Quiet (inlet p) X) : p.Rigid X :=
  let ⟨b,q⟩ := q
  ⟨b, fun _ t => by simpa only [inlet,flip_flip] using! q _ (flipped (above t))⟩

lemma parts {X A B l} (r : p.Rigid X) (t : (p.price I).IsCut l A X B) :
    p.Rigid A ∧ p.Rigid B := by
  have t' : (inlet p (flip I)).IsCut l A X B := by simpa only [inlet,flip_flip] using t
  exact (h.basin.quiet_parts (h.quiet r) (flipped (above zero_lt_one)) t').imp
    rigid_of_quiet rigid_of_quiet

end Alpine

end OAI.NumberTheory.Langlands.Price.Highland
