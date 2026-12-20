module

public import OAI.NumberTheory.RankCircuits.Aero.Flex

/-! # Chip cost: spinning to infinite temperature then infinite steepness -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Inner
open Chip Spectrum Set Filter Topology
variable {S : Scene} {K L : Type} [Field K] [Field L]
  (d : Inner K L) (i : d.State S)
open Spool
variable {R α β : Type} (n : ℕ)
variable (r : d.Rep S) [Finite α] [Finite β]
  {a b c : Config S K α} {t w j : Extras S R L α}

def spin : Ultrafilter (ℕ × d.State S) :=
  (Ultrafilter.of atTop).bind fun n => r.u.map (Prod.mk n)

lemma eventually_spin {P : ℕ × d.State S → Prop}
    (h : ∀ᶠ n in atTop, ∀ᶠ i in r.f, P (n,i)) :
    ∀ᶠ x in d.spin r, P x :=
  eventually_bind.mpr (h.filter_mono (Ultrafilter.of_le _))

lemma tendsto_snd_spin : Tendsto Prod.snd (d.spin r).toFilter r.f :=
  fun _ h => d.eventually_spin r (.of_forall fun _ => h)

def fare (c : Config S K α) (t : Extras S R L α) :=
  limUnder (d.spin r).toFilter fun x => play (d.board x.2 x.1 c t)

private lemma settle {ι : Type*} (l : Ultrafilter ι) (x : ι → EReal) :
    Tendsto x l (𝓝 (limUnder l x)) :=
  tendsto_nhds_limUnder ⟨_, (l.map x).le_nhds_lim⟩

lemma tendsto_fare (c : Config S K α) (t : Extras S R L α) :
    Tendsto (fun x => play (d.board x.2 x.1 c t)) (d.spin r).toFilter (𝓝 (d.fare r c t)) :=
  settle (d.spin r) (fun x => play (d.board x.2 x.1 c t))

lemma fare_eq {x : Config S K β} {y : Extras S R L β}
    (h : ∀ᶠ n in atTop, ∀ i, play (d.board i n a t) = play (d.board i n x y)) :
    d.fare r a t = d.fare r x y :=
  tendsto_nhds_unique ((d.tendsto_fare r a t).congr'
    (d.eventually_spin r (h.mono fun _ hn => .of_forall hn))) (d.tendsto_fare r x y)

lemma fare_le (h : ∀ n i, play (d.board i n a t) ≤ play (d.board i n b w)) :
    d.fare r a t ≤ d.fare r b w :=
  le_of_tendsto_of_tendsto' (d.tendsto_fare r a t) (d.tendsto_fare r b w) (fun _ => h _ _)

private lemma plus_fee {ι : Type*} {l : Filter ι} {x y : ι → EReal} {a : EReal} {b : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 (b:EReal))) :
    Tendsto (fun i => x i + y i) l (𝓝 (a+b)) :=
  (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).tendsto.comp
    (hx.prodMk_nhds hy)

lemma fare_charge {p : ℝ}
    (h : ∀ e : ℝ, p < e → ∀ᶠ n in atTop, ∀ᶠ i in r.f,
      play (d.board i n a t) ≤ play (d.board i n b w) + e) :
    d.fare r a t ≤ d.fare r b w + p := by
  refine ge_of_tendsto (plus_fee tendsto_const_nhds
    (EReal.tendsto_coe.mpr (tendsto_id'.mpr (nhdsWithin_le_nhds (s:=Ioi p))))) ?_
  refine (eventually_mem_nhdsWithin).mono fun e he => ?_
  exact le_of_tendsto_of_tendsto (d.tendsto_fare r a t)
    (plus_fee (d.tendsto_fare r b w) (tendsto_const_nhds (x:=(e:EReal)))) (d.eventually_spin r (h e he))

lemma fare_charge_zero
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ᶠ i in r.f,
      play (d.board i n a t) ≤ play (d.board i n b w) + e) :
    d.fare r a t ≤ d.fare r b w := by simpa using d.fare_charge r h

lemma fare_raw_pay (t : Extras S R L α) {f : d.State S → ℝ} {p}
    (hf : Tendsto f r.f (𝓝 p)) (h : ∀ i, d.raw i a ≤ d.raw i b + coin (f i)) :
    d.fare r a t ≤ d.fare r b t + p := by
  refine d.fare_charge r fun e he => .of_forall fun n => ?_
  filter_upwards [hf.eventually_le_const he] with i hi
  refine play_pay ?_
  rw [board,board,add_right_comm _ _ (coin e),← plant_coin,← map_add]
  gcongr
  exact (h i).trans (add_le_add le_rfl (coin_mono hi))

variable [Nonempty α] [Nonempty β]

lemma fare_prod {x : Config S K β} {y : Extras S R L β}
    (h : Disjoint (used t) (used y))
    {f g : ℝ} (hf : d.fare r a t = f) (hg : d.fare r x y = g) :
    d.fare r (a.prod x) (t.map (Extra.pull Prod.fst) + y.map (Extra.pull Prod.snd)) = ↑(f+g) := by
  rw [EReal.coe_add,← hf]
  refine tendsto_nhds_unique (d.tendsto_fare r _ _)
    ((plus_fee (d.tendsto_fare r a t) (hg ▸ d.tendsto_fare r x y)).congr fun _ => ?_)
  rw [Config.prod,board_add,board_pull,board_pull,
    play_prod (d.board_wound _ _ _ Subset.rfl) (d.board_wound _ _ _ Subset.rfl) h]

lemma fare_convex {u : ℝ} (hu : u ∈ Icc 0 1)
    (ha : a.Good) (hb : b.Good) (h : Config.Mix u a b c) (h' : Mix u t w j)
    {f g : ℝ} (hf : d.fare r a t = f) (hg : d.fare r b w = g) :
    d.fare r c j ≤ ↑((1-u)*f+u*g) := by
  obtain ⟨fee,hl,hh⟩ := d.board_convoy hu r ha hb h h'
  by_contra! bad
  obtain ⟨v,hv,hv'⟩ := EReal.exists_between_coe_real bad
  let e := (v-((1-u)*f+u*g))/2
  have he : 0 < e := half_pos (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hv))
  apply hv'.not_ge
  refine le_of_tendsto (d.tendsto_fare r c j) ?_
  have hfee : Tendsto (fun x => fee x.2) (d.spin r).toFilter (𝓝 0) := hl.comp (d.tendsto_snd_spin r)
  filter_upwards [
    (d.tendsto_fare r a t).eventually_le_const (show _ < ↑(f+e) by rw [hf,EReal.coe_lt_coe_iff]; simpa),
    (d.tendsto_fare r b w).eventually_le_const (show _ < ↑(g+e) by rw [hg,EReal.coe_lt_coe_iff]; simpa),
    hfee.eventually_le_const he,
    d.eventually_spin r (P:=fun x => Convoy (d.window hu x.2)
      (d.board x.2 x.1 a t) (d.board x.2 x.1 b w) (d.board x.2 x.1 c j) (fee x.2)) (.of_forall hh)] with x h₁ h₂ h₃ h₄
  exact (h₄.le echo h₁ h₂).trans (EReal.coe_le_coe (by unfold e at *; linarith))
