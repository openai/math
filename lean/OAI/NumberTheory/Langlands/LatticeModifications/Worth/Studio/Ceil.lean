module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Studio.Socket

/-! # Ceiling on the first vertical increment -/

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

variable {i : I} {A : Badges} (x : Passenger P r D z i A)

variable [Roofs]
  {m : σ.F.I} {n : ℕ} {j : ℝ} {d : (σ.hall m).Fees} {f : σ.O.Fee}

variable [Campaign.HaveLandings] [VentLaw]

include st

lemma tail (c : σ.Pearl m n j d f) {a q G}
    (pay : σ.Covers m G (paint (r.here A.width,j)) d 1)
    (b : σ.Budget m G (σ.one m) a q) :
    TailLE (x.roof (σ.ticket n j f a)) ⊥ q := by
  have w := Summit.Budget.stocked b c.late pay (by rw [st.turn.ap]; exact c.radiant.toBright)
  have v := w.tail (k := Ω ⊓ a) (st.office x) (x.total st.turn j) (fun _ hk => hk.1)
  rwa [st.turn.ap,x.sigma,one_mul,st.bid x c] at v

open Summit

lemma ceiling_step (c : σ.Pearl m n j 0 0) (one : σ.Pearl m n j (σ.one m) (addC 0 1))
    {a q G} (b : σ.Budget m G (σ.one m) a q) :
    ∀ᶠ i in r.U.f, ∀ A, ok r D i A →
      σ.Covers m G (paint (r.here A.width,j)) 0 1 →
      (reg D z i A).gain (σ.ticket n j 0 a) (σ.ticket n j (addC 0 1) a) ≤ q := by
  filter_upwards [st.passengers,st.room c a,st.room one a] with i h lo hi A ok pay
  let x := h A ok
  rw [← one_mul q]
  refine x.gain_le (lo A ok) (hi A ok) zero_le_one (fun y => ?_)
    ((st.tail x one ?_ b).le le_rfl bot_le)
  · unfold ticket Airspace.reading
    split
    · exact (add_assoc _ _ _).ge
    exact le_add_of_nonneg_right zero_le_one
  · have eq : (σ.X m).farm.cl (σ.one m) = 0 :=
      by rw [one_eq]; exact u.air.cl_flat (σ.hall m) 1
    unfold Covers at *
    rwa [eq, ← map_zero (σ.X m).farm.cl]

lemma ceiling : Ceiling r D (σ.eagle k) paint z := by
  intro x j _ pj wide ε pe
  obtain ⟨m,G,_,near,b⟩ := st.deals.ceiling wide ε pe
  have t := (paint.continuous_of_finiteDimensional.tendsto (x,j)).comp
    (tendsto_id.prodMk_nhds tendsto_const_nhds)
  refine ⟨_, t.eventually near, ?_⟩
  have u : Tendsto (fun n : ℕ => (n,j)) atTop (atTop ×ˢ 𝓝 j) :=
    tendsto_id.prodMk tendsto_const_nhds
  filter_upwards [u.eventually (st.sound.pearl_zero pj),
    u.eventually (st.sound.pearl_one pj)] with n c one a
  rw [mul_comm (mass Ω a)]
  exact st.ceiling_step (c m) (one m) (b a)

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications.Worth
