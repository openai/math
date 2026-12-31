module
public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Fashion
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Voiced
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.PagesSeq

/-! # Bills for local pricing -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Sale

open FieldSetup Wall Insertion
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p} {h : Hall u l}
  {x : h.Blaze}

open Garland Filter

variable (r : Sale x) (F₀ : S.Metar) (v : PieSeason) (c : ℝ) (k : r.a.knot)

def Coin (d : x.Dock) (y : Σ i, h.pose i) (lo hi : ℝ) : Prop :=
  h.r.Voiced h.A u.vox y.1 y.2 ∧
  ∃ w : l.Window, w.1 = 1 ∧ Mild (fashion x y.2 w) F₀ v.s (r.θ*c) ∧
    v.Claim (r.θ*c) r.H lo hi (r.read c k v d (fashion x y.2 w))

def Purse (k : r.a.knot) (y : Σ i, h.pose i) :=
  Bills Finset.univ (fun d => r.Coin F₀ v c k d y)

structure Loose : Prop extends r.Ready c where
  kit : 1 ≤ v.B
  error : (Fintype.card x.Dock : ℝ) / v.B ≤ r.ε / 4
  trend : ∀ᶠ i in u.U.f, r.Trend F₀ v.s c i

variable {r F₀ v c k}

def addOn (r : Sale x) (c) (k : r.a.knot) :=
  r.θ*c * (r.plus k + r.ε/2)



lemma Loose.pay (hr : r.Loose F₀ v c)
    {y : Σ i, h.pose i} (hy : h.r.Voiced h.A u.vox y.1 y.2)
    (trend : r.Trend F₀ v.s c y.1)
    {z : r.Z} (yum : r.yummy c y z)
    (hit : r.a.Hit r.w c z) (k : r.a.knot)
    {δ} (approx : |δ - ∑ j ∈ k.paid, (r.a.grid r.w c z).bid j| < r.ε / 4) :
    let ask := (δ+1) * (r.θ*c) - r.addOn c k
    ∃ a b, r.Purse F₀ v c k y a b ∧ ask ≤ a ∧
      (k.colors = (r.a.grid r.w c z).close r.a.c.τ →
        max b 0 ≤ ask + r.ε * (r.θ*c)) := by
  obtain ⟨w,off,mild,gift⟩ := trend y.2 z yum
  obtain ⟨wage,rd,lo,hi⟩ := hr.readout gift hit k hr.kit
  let t := r.θ*c
  let l d := t * wage d - t/v.B
  let u' d := t * wage d + t/v.B
  let grid := r.a.grid r.w c z
  classical
  let u d := if k.colors = grid.close r.a.c.τ then u' d else r.H
  have err := mul_le_mul_of_nonneg_left hr.error hr.cash.le
  conv_lhs at err => rw [← mul_div_assoc, mul_comm (r.θ*c),mul_div_assoc]
  obtain ⟨alo,ahi⟩ := abs_lt.mp approx
  dsimp only [addOn]
  refine ⟨_,_,⟨l,u,fun d _ => ⟨hy,w,off,mild,Or.inr ⟨_,rd d,le_rfl⟩, ?_⟩,
    le_rfl, le_max_left _ _⟩, ?_, ?_⟩

  · unfold u
    split
    · rename_i eq
      exact Or.inr ⟨_,(hi eq).1 d,le_rfl⟩
    · exact Or.inl le_rfl
  · refine le_trans ?_ (Finset.sum_le_sum fun d _ => le_max_left (l d) 0)
    unfold l t
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left lo hr.cash.le,
      mul_le_mul_of_nonneg_left ahi.le hr.cash.le,err]
  · intro eq
    obtain ⟨-,nn,earn⟩ := hi eq
    rw [max_eq_left (Finset.sum_nonneg fun d _ => le_max_right (u d) 0)]
    refine le_trans (Finset.sum_le_sum (g := u') fun d _ => max_le ?_ ?_) ?_
    · exact le_of_eq (ite_eq_left eq)
    · exact add_nonneg (mul_nonneg hr.cash.le (nn d))
        (div_nonneg hr.cash.le (zero_le_one.trans hr.kit))
    · unfold u' t
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_left earn.le hr.cash.le,
        mul_le_mul_of_nonneg_left alo.le hr.cash.le,err]


variable [Serre.Available.{0}]

lemma Loose.serves (hr : r.Loose F₀ v c)
    (voice : h.r.Articulate h.A u.vox u.U)
    (pays : ∀ k, PaysPages (h.book x.P).book (h.book x.Q).book r.H (r.Purse F₀ v c k)) :
    Serves x r.w r.θ c (r.yummy c) r.a r.H r.ε := by
  classical
  intro k D E Δ taste
  let lo s := (Δ s + 1) * (r.θ*c) - r.addOn c k
  let hi s := if s ∈ E then lo s + r.ε * (r.θ*c) else r.H
  have lp : LocalPrices (r.Purse F₀ v c k) D r.H lo hi := by
    intro s hs δ hδ
    obtain ⟨n,hn⟩ := Station.mem_home.mp (taste.home hs)
    filter_upwards [taste.flavor s hs (r.ε/4) (by have := hr.gap; positivity), hn,
      s.tendsto.eventually (voice n), s.tendsto.eventually hr.trend] with y hy home voiced trend
    obtain ⟨z,yum,hit,on,approx⟩ := hy
    obtain ⟨a,b,pay,l,g⟩ := hr.pay (voiced _ home.1) trend yum hit k approx
    refine ⟨a,b,pay,(min_le_left ..).trans ((l.trans (le_max_left ..)).trans
      (le_add_of_nonneg_right hδ.le)), le_trans ?_ (le_add_of_nonneg_right hδ.le)⟩
    unfold hi
    split
    · rename_i he
      exact (min_le_left ..).trans (g (on he))
    · exact min_le_right ..

  have nn : 0 ≤ r.addOn c k :=
    mul_nonneg hr.cash.le (add_nonneg (Baste.plus_nn hr.sound ..) (half_pos hr.gap).le)
  refine ⟨_,_,((pays k).pricing hr.ceiling.le lp).shift nn,fun s _ => ?_,fun s he => ?_⟩
  · unfold lo
    exact le_of_eq (by ring)
  · unfold hi
    rw [ite_eq_left he]
    unfold lo
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Sale
