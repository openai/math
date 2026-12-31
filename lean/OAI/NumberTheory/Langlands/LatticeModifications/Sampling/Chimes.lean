module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Strike

/-! # The spray runs through strikes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}


open UFrame Filter
open scoped Ultra
open MulOpposite _root_.Topology

variable {i : Fin d}
open Touch Nozzle
variable {c : Alto B i} {δ : ℝ} {L : Filter (Touch ct c δ)} (cr : Crown L)
  (v : Atrium H)
  {I : Type} {V : Finset c.K.Places}

namespace CrownRun

variable {x : I → Touch ct c δ} {l : Filter I}
  (t : Tendsto x l L)
  {J : I → Fount F} {Γ : ∀ n, CFF.Frame F.K V (J n).A}
  (s : ∀ n, Strike (x n) (J n) (Γ n))
  (short : ∀ r : ℝ, 0 < r → ∀ᶠ n in l, LegsBound (Γ n) V r)

include cr t

lemma near (a) : Slight l (fun n => (x n).val a - (x n).locval (c.g a)) := by
  obtain ⟨r,h,b⟩ := cr.near a
  obtain ⟨_,m,h⟩ := exists_between (max_lt h zero_lt_one)
  obtain ⟨le,p⟩ := max_lt_iff.mp m
  exact ⟨_,neg_pos.mpr (Real.log_neg p h), (t.eventually b).mono (fun _ e => by
    rw [neg_neg,Real.exp_log p]; exact e.trans le.le)⟩

lemma zero {a} (e : c.g a = 0) : Slight l (fun n => (x n).val a) := by
  simpa [e,locval] using near cr t a

include v

lemma chord_slight {j} (h : j < i) : Slight l (fun n => (x n).chord j) := by
  simp only [chord,div_eq_mul_inv]
  exact (zero cr t (c.front_zero v h)).mul fun r p => by
    have f : Tendsto (fun n => ‖(x n).locval c.foot‖⁻¹) l (𝓝 1) := by
      rw [←inv_one]
      exact ((cr.full _ (c.foot_nz v)).comp t).inv₀ one_ne_zero
    filter_upwards [f.eventually (ge_mem_nhds (Real.one_lt_exp_iff.mpr p))] with n g
    rwa [norm_inv]

include s short

lemma proj (sub : c.L ⊆ V) (u) :
    Slight l (fun n => (s n).chordAim.goal u - (s n).hue (c.g (c.a.coords u))) := by
  rcases u with _|(j|j)
  · apply (zero cr t (c.clock_zero v)).mono
    refine Eventually.of_forall fun n => ?_
    change ‖algebraMap F.K _ _ - (s n).hue (c.g c.a.clock)‖ ≤ _
    rw [c.clock_zero v,map_zero,sub_zero,norm_algebraMap,norm_one,mul_one]
  · let k : Fin d := ⟨j, by omega⟩
    have z : c.g (c.a.coords (some (.inl j))) = 0 := c.front_zero v (j := k) j.isLt
    simp only [z,map_zero,sub_zero]
    refine Slight.mul ((chord_slight cr v t (j := k) j.isLt).mono
      (z := fun n => algebraMap F.K (J n).B ((x n).chord k))
      (.of_forall fun n => by simp)) (mild_evalReg Γ short sub c.foot)
  apply (near cr t (c.a.extra j)).mono
  refine Eventually.of_forall fun n => ?_
  change ‖algebraMap F.K _ _ + (s n).hue _ - (s n).hue (c.g (c.a.extra j))‖ ≤ _
  rw [add_sub_cancel_right,norm_algebraMap,norm_one,mul_one]


lemma runs {sub : c.L ⊆ V} {d}
    (sh : c.a.spray.Shield c.g.hom d)
    (clear : Clears sub d)
    {r : I → ℝ} (hr : Tendsto r l (𝓝 0)) :
    ∀ᶠ n in l, (s n).Chimes (r n) := by
  obtain ⟨J',f,y,hit,near'⟩ := c.a.spray.run (fun n => (s n).chordAim)
    sh _ (mist_evalReg Γ short clear) (fun a => (near cr t a).mono
      (.of_forall fun n => by
        rw [show (J n).ev _ = _ from (s n).eval _]
        exact le_rfl))
    (proj cr v t s short sub)
  have e : ∀ᶠ n in l, ∀ a ∈ c.ink,
      ‖y n a - (f n).move ((s n).hue (c.g a))‖ ≤ Real.exp (-r n) := by
    refine (eventually_all_finite c.ink_finite).mpr fun a _ => ?_
    obtain ⟨_,p,k⟩ := near' a
    filter_upwards [k,hr.eventually (ge_mem_nhds p)] with n h le
    exact h.trans (Real.exp_le_exp.mpr (neg_le_neg le))
  filter_upwards [hit,e] with n h b
  exact (s n).chimes _ h b

end CrownRun

private lemma check_all {l : Filter I} {p : I → Prop}
    (h : ∀ {A : Type} {f : Filter A} [f.NeBot] {x : A → I}, Tendsto x f l →
      (∀ a, ¬ p (x a)) → False) :
    ∀ᶠ i in l, p i := by
  by_contra e
  let v : {i // ¬ p i} → I := Subtype.val
  have : (comap v l).NeBot := by
    apply comap_neBot
    intro s hs
    by_contra! d
    exact e (mem_of_superset hs fun i hi => by_contra fun q => d ⟨i,q⟩ hi)
  exact h (show Tendsto v (comap v l) l from tendsto_comap) (fun a => a.property)

include cr v

lemma Touch.Crown.chimes :
    ∀ᶠ V in (atTop : Filter (Finset c.K.Places)),
      ∃ r > 0, ∀ᶠ x in L,
        ∀ (J : Fount F) (Γ : CFF.Frame F.K V J.A) (s : Strike x J Γ),
          LegsBound Γ V r → s.Chimes r := by
  obtain ⟨d,f,n,sh⟩ := c.a.spray.shield c.g.hom
  filter_upwards [eventually_clears f n] with V clear
  obtain ⟨sub,h⟩ := clear
  have e : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ L,
      ∀ (J : Fount F) (Γ : CFF.Frame F.K V J.A) (s : Strike p.2 J Γ),
          LegsBound Γ V p.1 → s.Chimes p.1 := by
    apply check_all
    intro A g ne p t bad
    push Not at bad
    choose J Γ s short fails using bad
    have hr := (tendsto_fst.comp t).mono_right nhdsWithin_le_nhds
    obtain ⟨n,k⟩ := (CrownRun.runs cr v (tendsto_snd.comp t) s (fun r p => by
      filter_upwards [hr.eventually (ge_mem_nhds p)] with n l
      exact fun i hi z => (short n i hi z).trans l) sh h hr).exists
    exact fails n k
  exact ((eventually_mem_nhdsWithin).and e.curry).exists

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
