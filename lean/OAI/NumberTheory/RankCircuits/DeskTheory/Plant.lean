module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Lift

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)

variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}

variable {T : Config S K α} {b : Band} {f : α → 𝓞 K} {t : ℝ}

def Shutter (b : Band) (t : ℝ) (e : Band) : Prop :=
  -1 < t ∧ t < 1 ∧ e.a = b.a/(1+t) ∧ e.b = b.b/(1-t)

lemma shutter_zero (b : Band) : Shutter b 0 b := by simp [Shutter]

lemma planted {A : Arena C v.2} {w : World S v.1 α} (h : (x.attach T).Watches A w)
    (mem : ⟨b,f,t,1⟩ ∈ T.sensors)
    {e : Band} (he : Shutter b t e) (F : Frame S) (j : Band) (hj : j.Inside e) :
    w.Tag F (F.slab j) v.2 1 f := by
  apply (w.tag_one F (F.slab_cell j) _ _).mpr
  rw [← norm_eq_zero]
  let word := (Word.leaf (fun i => v.2 (f i))).cut F _ (F.slab_cell j)
  suffices w.N word ≤ 0 by
    simpa [World.N, word, Model.Symbol.eval] using this
  rcases he with ⟨ht, ht', ea, eb⟩
  have hp := neg_lt_iff_pos_add'.mp ht
  have hm := sub_pos.mpr ht'
  let δ := min (j.a * (1+t) - b.a) (b.b - j.b * (1-t))
  have pos : 0 < δ :=
    lt_min (sub_pos.mpr ((div_lt_iff₀ hp).mp (ea ▸ hj.1)))
      (sub_pos.mpr ((lt_div_iff₀ hm).mp (eb ▸ hj.2)))
  have tn : Tendsto Clock.now horizon atTop :=
    tendsto_atTop.2 Clock.eventually_now
  apply le_of_tendsto_of_tendsto (h.atWord word)
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tn.atTop_mul_const pos))
  filter_upwards [h.exposed, tn.eventually (eventually_gt_atTop 0)] with s hs hn
  let z : Sensor K Ω := ⟨b,f ∘ x.port,s.now*t,s.now⟩
  dsimp [Session.signal, word]
  rw [Word.map,Word.map]
  refine A.sensor hs.valid (z := z) ?_ ?_ (hs.held.comp f) F j (s.now * δ) ?_
  · dsimp only [Reel.bare]
    rw [Reel.attach_cfg,sensors_add]
    apply Multiset.mem_add.mpr
    right
    rw [pull,sensors_map,scale,sensors_map]
    refine Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr ⟨_,mem,rfl⟩,?_⟩
    simp [z]
  · exact ⟨sub_neg.mpr (mul_lt_of_lt_one_right hn ht'), by
      simpa [add_comm, z, Sensor.plus, mul_add] using mul_pos hn hp⟩
  · intro r hr
    dsimp [z, Sensor.tent, Sensor.plus, Sensor.minus]
    have d₁ : δ ≤ r * (1+t) - b.a :=
      (min_le_left _ _).trans (by gcongr; exact hr.1.le)
    have d₂ : δ ≤ b.b - r * (1-t) :=
      (min_le_right _ _).trans (by gcongr; exact hr.2.le)
    exact le_min (by linarith [mul_le_mul_of_nonneg_left d₁ hn.le])
      (by linarith [mul_le_mul_of_nonneg_left d₂ hn.le])

lemma Estate.plant [WAPI] [IsGalois ℚ K] {k : Kit C} (E : Estate k) (hx : x.Stock)
    (hT : T.Good) (mem : ⟨b,f,t,1⟩ ∈ T.sensors)
    {e : Band} (he : Shutter b t e) :
    (k.desk (hx.upgrade hT)).Tag e f := by
  intro v F j hj
  exact World.TagRules.carries_tag ((E.intermediate hx hT v).comp f) (F.slab_cell j)
    ⟨j.a,j.b,subset_rfl⟩ (planted ((hx.attach hT).watches _) mem he F j hj)

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
