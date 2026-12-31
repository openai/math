module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Studio.Socket
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Economy

/-!
# Two-price comparison

The marker sale with positive difference selector pays exact
displacement bound: the arbitrarily small dock used for strict
selection can be reinstated at bounded slope by constant shelves.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter _root_.Topology Set PIT Custodian Supply Wall Pillar

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {s : Spire l}
  {u : EaglePath s} {Ω : Mask S}
  {K : LabelKit} {R : RateAtlas K}
  {I : Type} {M : Machine I} {lm : Lamps M} {h : Holders lm} {b : Books h.gears}
  {H : Fleet R p} {t : Terrain l y}

namespace Studio
variable [Vent]
  {σ : Summit u Ω} {k : Crown u.D}
  {P : Parade H t b} {r : PIT.Station I} {D : Deck r.U}
  {paint : Paint S r} {z : Booklet h b s.Pair}
  (st : Studio σ k P r D paint z)

omit [GenericKit] [VelocityKit] [Serre.Available] [Vent] in
private lemma tail_restore {E : Type*} [Lattice E] [Ranked E] [Lowers E] [OrderBot E]
    {x y : E} {c q} (h : TailLE x ⊥ c)
    (est : ∀ δ, 0 < δ → δ ≤ 1 → TailLE (lower δ x) y (q + δ)) :
    TailLE x y q := by
  intro t ht
  have lim : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  rw [show t*q = 0*c + t*(q+0) by ring]
  refine ge_of_tendsto ((lim.mul_const c).add ((lim.const_add q).const_mul t)) ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with δ d
  apply (clip_triangle x (lower δ x) y t).trans
  exact add_le_add
    ((clip_le ..).trans ((h.le le_rfl bot_le).gap_le d.1.le le_rfl))
    (est δ d.1 d.2 t ht)

variable {i : I} {A : Badges} (x : Passenger P r D z i A)

variable [Roofs]
  {m : σ.F.I} {n : ℕ} {j : ℝ} {d : (σ.hall m).Fees} {f : σ.O.Fee}

  {e : (σ.hall m).Fees} {g : σ.O.Fee}

variable [Campaign.HaveLandings] [VentLaw]

include st

lemma tail_compare (low : σ.Pearl m n j d f) (high : σ.Pearl m n j e g)
    {a q G} (pay : σ.Covers m G (paint (r.here A.width,j)) e 1)
    (b : σ.Budget m G (e - d) a q)
    (rh : (reg D z i A).crate.Room (σ.ticket n j g a)) :
    TailLE (x.roof (σ.ticket n j g a)) (x.roof (σ.ticket n j f a)) q := by
  refine tail_restore (x.tail rh) ?_
  intro δ pd le
  have tr := b.trades high.late pd pd
  have cov := pay.pays (st.restores x j) (e-d) δ
  rw [st.turn.ap] at cov
  have est := cov.tail_trim (st.office x) (k := Ω ⊓ a) tr (fun _ h => h.1)
    high.radiant low.radiant.toBright pd.le le rfl le_rfl
  rwa [st.bid x low, st.bid x high, x.sigma,
    mul_comm (q+δ), ← mul_assoc, div_mul_cancel₀ _ (by positivity), one_mul] at est

lemma drain (low : σ.Pearl m n j d f) (high : σ.Pearl m n j e g)
    {a q G} (b : σ.Budget m G (e - d) a q)
    {w : ℝ} (pos : 0 ≤ w) (eff : AG.VDivR.Effective (d + w • σ.one m - e)) :
    ∀ᶠ i in r.U.f, ∀ A, ok r D i A →
      σ.Covers m G (paint (r.here A.width,j)) e 1 →
      (reg D z i A).gain (σ.ticket n j f a) (σ.ticket n j g a) ≤ w*q := by
  filter_upwards [st.passengers, st.room low a, st.room high a] with i h lo hi A ok pay
  let x := h A ok
  exact x.gain_le (lo A ok) (hi A ok) pos (high.dome_gap low pos eff a)
    (st.tail_compare x low high pay b (hi A ok))

lemma dribble (U : UFrame (ℕ × Mask S)) (age : Tendsto Prod.fst U.f atTop)
    (pos : ∀ᶠ a in U.f, 0 < mass Ω a.2) :
    ∃ offer, σ.Selected offer ∧ Dribble r D (σ.eagle k) paint z U offer := by
  obtain ⟨u,sel,deal⟩ := st.deals.dribble U pos
  refine ⟨u,sel,?_⟩
  intro x j _ pj _ f g p hf hg _ leak ε pe
  obtain ⟨m,G,d,e,w,_,pw,rd,re,_,eff,near,b⟩ := deal _ _ _ _ leak.self_of_nhds
  have lim : Tendsto paint (𝓝 x ×ˢ 𝓝 j) (𝓝 (paint (x,j))) := by
    rw [← nhds_prod_eq]
    exact paint.continuous_of_finiteDimensional.tendsto _
  obtain ⟨X,hX,J,hJ,pay⟩ := mem_prod_iff.mp (lim.eventually near)
  obtain ⟨N,hN,U',hU',issue⟩ := mem_prod_iff.mp
    ((st.pearls pj hf.mem).and (st.pearls pj hg.mem))
  refine ⟨X,hX,J ∩ U',inter_mem hJ hU',?_⟩
  filter_upwards [age.eventually (eventually_mem_set.mpr hN), b, pos] with a n b hp t ht
  obtain ⟨lo,hi⟩ := issue (a := (a.1,t)) ⟨n,ht.2⟩
  refine (st.drain (lo m d rd) (hi m e re) b pw.le eff).mono ?_
  intro i h A ok hx
  refine (h A ok (pay ⟨hx,ht.1⟩)).trans ?_
  rw [mul_div_cancel₀ _ pw.ne']
  gcongr
  exact le_add_of_nonneg_right pe.le

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications.Worth
